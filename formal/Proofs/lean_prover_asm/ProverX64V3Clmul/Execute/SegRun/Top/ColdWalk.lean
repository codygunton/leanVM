module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolCold
public import ProverX64V3Clmul.Execute.SegRun.Top.Rebase
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMove
public import ProverX64V3Clmul.Pool.SegRun.ColdCode
public import ProverX64V3Clmul.Pool.SegRun.Dispatch
public import ProverX64V3Clmul.Runtime.SetupStopIn
public import ProverX64V3Clmul.Runtime.DispKit.NamedCall
public import ProverX64V3Clmul.Runtime.DispKit.InitNamed
public import ProverX64V3Clmul.Runtime.DispKit.InitStep
import ProverAsm.Commit.X64.Keep.PubFlag
import ProverAsm.Heavy

/-!
# The segments' dispatch sets the pool up (x86-64)

`cold_setup`: from the site's start (`2006`) with two threads or more and no pool, through the call of `POOL`'s setup (`2027` to `4380`), to the
dispatch lock (`2028`), with the pool that the setup made at home in the call. The only stops are those of the setup (`Stp`, `ColdStop`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall (FrameFit SiteG wakeSt_stk)
open ProverX64V3Clmul.Pool.SegRun
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The site where the segments' dispatch starts with no pool**: two threads or more, `POOL` not set up, `TOPOLOGY` detected; the call's stack is off
the image and off the dispatcher's line. -/
structure ColdSite [Kraken.Labels] (I : Image) (c : Ctx) (σ : RtState) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (d : DataMem) : Prop where
  cold : ColdAt I c.rt σ tb off line (c.virt d)
  link : ImageLink I tb
  sub : setupImage.Sub I
  topo : TopologyAt c.threads d
  two : 2 ≤ c.threads
  lt : c.threads < 2 ^ 64
  rt : RtPre c.rt (c.S + segRunFrame) σ (c.virt d)
  stk : ∀ q, scratchRet c.m0 (c.S + segRunFrame) q →
    ¬ ProverAsm.Statement.Commit.X64.InRegions (imageRegions I tb) q ∧ ¬ InRange (lineBlock line).1 (lineBlock line).2 q

/-- **`s` is the call of `POOL`'s setup and `e` its return, with the pool `p`, `wp` that it made**, for the image `I`. For the prover's image this is what `SetupBack` says of a setup in the build. -/
def SegSetupAt [Host] (I : Image) (rt : Runtime) (Si : Nat) (σ σ' : RtState) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (T : Nat) (p wp : BitVec 64) (s e : MachineState) : Prop :=
  s.pc = Kraken.label! poolInitLabel ∧ ColdAt I rt σ tb off line s.data ∧ SetupStack I Si σ tb line s.data ∧ e.pc = retOf s.data ∧ rspOf e.data = rspOf s.data + 8#64 ∧ SetUp I rt Si σ σ' tb off line T p wp s.data e.data

/-- **The site's places before there is a pool.** -/
def noPool (tb : BitVec 64) (off Sd : Nat) [Kraken.Labels] : PoolPlace := ⟨0, 0, tb + addrOf workerIdDtpoffLabel, fun _ ↦ tb, off, Sd⟩

end

public section

variable [Host] {I : Image} {c : Ctx} {σ : RtState} {tb : BitVec 64} {off Si Sd : Nat} {line : BitVec 64 × Nat} {d : DataMem} {q : BitVec 64}

namespace ColdSite

/-- `IN_TASK` is in the image. -/
theorem it_region (h : ColdSite I c σ tb off line d) : (tb + addrOf inTaskDtpoffLabel, 1) ∈ imageRegions I tb :=
  Obj.region (o := .cell (inTaskDtpoffLabel, 1)) (setupObj_in h.sub inTask_obj)

/-- A byte of the call's stack. -/
theorem stack (h : ColdSite I c σ tb off line d) (hq : scratchRet c.m0 (c.S + segRunFrame) q) : (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 :=
  ⟨BarFix.mapped h.rt.1.2.2 hq, h.rt.2.2.2.1 q hq, fun l hl i hi hx ↦ h.rt.2.2.2.2.2 l hl i hi (by rw [BarFix.one hx]; exact hq)⟩

/-- **The state stays** where the site's own code wrote its stack and `IN_TASK`. -/
theorem same (h : ColdSite I c σ tb off line d) {m : MachineData} (hk : Kept d m.dmem)
    (hs : SameOutside d m.dmem fun q ↦ scratchRet c.m0 (c.S + segRunFrame) q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    ColdAt I c.rt σ tb off line m ∧ TopologyAt c.threads m.dmem := by
  have hit := h.cold.image _ h.it_region
  have hgi : GotApart (tb + addrOf inTaskDtpoffLabel) 1 := h.link.got h.it_region
  have got : ∀ {l : Kraken.Label}, l ∈ runtimeSyms → ∀ {q}, InRange (gotAddr l) 8 q → ¬ GotApart q 1 := fun {l} hl' {q} hq hg ↦ by
    refine hg l hl' (q - gotAddr l).toNat hq ?_
    rw [addr_of_sub']
    exact BarFix.self _
  have hag : ∀ q, σ.own q ∨ (ProverAsm.Statement.Commit.X64.InRegions (imageRegions I tb) q ∧ q ≠ tb + addrOf inTaskDtpoffLabel) ∨
      (∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) → m.dmem.get? q = d.get? q := fun q hq ↦ hs q fun hx ↦ by
    rcases hx with hx | hx
    · obtain ⟨-, h2, h3⟩ := h.stack hx
      rcases hq with hq | ⟨hq, -⟩ | ⟨l, hl', hq⟩
      · exact h2 hq
      · exact (h.stk q hx).1 hq
      · exact got hl' hq h3
    · have e := BarFix.one hx
      rcases hq with hq | ⟨-, hq⟩ | ⟨l, hl', hq⟩
      · exact (hit.2 q hx).1 hq
      · exact hq e
      · exact got hl' hq (e ▸ hgi)
  refine ⟨h.cold.same h.link h.sub hk hag fun q hq ↦ ?_, TopologyAt.of_agree h.topo fun i hi ↦ hag _ (.inr (.inl ⟨⟨_, Obj.region (setupObj_in h.sub topology_obj),
    ?_⟩, fun e ↦ ?_⟩))⟩
  · have hn : d.get? q = none := Option.isNone_iff_eq_none.1 (h.cold.hole q hq)
    refine Option.isNone_iff_eq_none.2 ?_
    rw [hs q fun hx ↦ ?_]
    · exact hn
    · rcases hx with hx | hx
      · have := (h.stack hx).1; rw [hn] at this; cases this
      · have := BarFix.mapped hit.1 hx
        have : (d.get? q).isSome := this
        rw [hn] at this; cases this
  · exact Nat.lt_of_lt_of_le (inRange_ofLt hi : InRange _ topoBytes _) (show topoBytes ≤ 24 by decide)
  · refine obj_disjoint h.link (setupObj_in h.sub topology_obj) (setupObj_in h.sub inTask_obj) nofun
      (Nat.lt_of_lt_of_le (inRange_ofLt hi : InRange (addrOf topologyLabel) topoBytes (addrOf topologyLabel + BitVec.ofNat 64 i)) (show topoBytes ≤ 24 by decide)) ?_
    rw [e]
    exact BarFix.self _

/-- **The site's head** needs no pool. -/
theorem headPlace (h : ColdSite I c σ tb off line d) (hF : FrameFit (c.S + WalkMem.walkFrame) c.R) :
    HeadPlace (site c (noPool tb off Sd) σ (fun _ ↦ line) d) where
  frame := hF
  map q hq := (h.stack ((stk_iff c d q).1 hq)).1
  topo := h.topo
  topoNw := by
    have h1 : NoWrap (addrOf topologyLabel) 24 := h.link.noWrap (Obj.region (setupObj_in h.sub topology_obj))
    unfold NoWrap topoBytes at *; omega
  tlt := h.lt
  topoOff q hq := by
    have hq24 : InRange (addrOf topologyLabel) 24 q := Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide)
    exact ⟨fun hs ↦ (h.stk q ((stk_iff c d q).1 hs)).1 ⟨_, Obj.region (setupObj_in h.sub topology_obj), hq24⟩, fun hi ↦
      obj_disjoint h.link (setupObj_in h.sub topology_obj) (setupObj_in h.sub inTask_obj) nofun hq24 hi⟩
  itStk hs := (h.stk _ ((stk_iff c d _).1 hs)).1 ⟨_, h.it_region, BarFix.self _⟩

end ColdSite

/-- **`cold_setup_src`, and std's and the random tables' statics there, with the call `s` of `POOL`'s setup and its return `e` named** (`SegSetupAt`), and the pool that this call made. -/
theorem cold_setup_std_call {W : BitVec 64 → Prop} {Stp : MachineState → Prop} {k : Nat} (hp : NativeRustcX64.Placed code k) (hinit : PoolInitOf W Stp c.rt Si tb off)
    (h : ColdSite I c σ tb off line d) (hF : FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (h16 : 8 ≤ c.S + WalkMem.walkFrame)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    NamedCall (fun s ↦ s.pc = Kraken.label! poolInitLabel) Stp (fun s e (g : RtState × BitVec 64 × BitVec 64) ↦ SegSetupAt I c.rt Si σ g.1 tb off line c.threads g.2.1 g.2.2 s e)
      (fun o st' ↦ ∃ s e σ' p wp, o = some (s, e, (σ', p, wp)) ∧ W p ∧ st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        (∀ o < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
          (∀ q, PoolMem p wp c.threads st'.data.dmem q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
          (∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
            ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q) ∧
          (∀ q, ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ScrSrc σ d tb line q) ∧
          StdUsable tb st'.data.dmem ∧ RandomStatics st'.data.dmem ∧
          SetupStep c (fun q ↦ PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem) st := by
  have hm := h.cold.main
  have hlo := hF.lo
  have hhi := hF.hi
  have base : (c.R - 16#64).toNat = c.R.toNat - 16 := by
    rw [BitVec.toNat_sub]; have := c.R.isLt
    simp only [BitVec.toNat_ofNat]; omega
  have e8 : c.R - 16#64 + 8#64 = c.R - 8#64 := by bv_omega
  have e16 : c.R - 16#64 + 16#64 = c.R := by bv_omega
  -- the walk's frame is on the call's stack
  have fr : ∀ {q}, InRange (c.R - 16#64) coldFrame q → scratchRet c.m0 (c.S + segRunFrame) q := fun {q} hq ↦ (stk_iff c d q).1 (by
    have h2 := hF.stkBase
    have := q.isLt
    unfold Pool.FinishCall.stk InRange at *
    unfold coldFrame at hq
    rw [BitVec.toNat_sub, base] at hq
    rw [BitVec.toNat_sub, h2]
    omega)
  have low : ∀ {q}, InRange (c.R - 16#64) 16 q → InRange (c.R - 16#64) coldFrame q := fun hq ↦ Nat.lt_of_lt_of_le hq (show 16 ≤ coldFrame by decide)
  have fnw : NoWrap (c.R - 16#64) coldFrame := by unfold NoWrap coldFrame; omega
  refine NamedCall.pre (seg_head (F := site c (noPool tb off Sd) σ (fun _ ↦ line) d) hp (h.headPlace hF) hit hwit hpc hrsp hmem)
    fun st1 ⟨hpc1, hrsp1, hdf1, hbx1, hk1, hs1⟩ ↦ ?_
  have hpc1 : st1.pc = Host.addrOf (k + 2024) := by
    rcases hpc1 with ⟨hpc1, -⟩ | ⟨-, hT⟩
    · exact hpc1
    · exact absurd hT (Nat.not_lt.2 h.two)
  have hk1 : Kept d st1.data.dmem := hk1
  have hs1' : SameOutside d st1.data.dmem fun q ↦ scratchRet c.m0 (c.S + segRunFrame) q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun q hq ↦
    hs1 q fun hi ↦ hq (.inr hi)
  obtain ⟨cold1, -⟩ := h.same hk1 hs1'
  have hPr : (addrOf poolLabel, 16) ∈ imageRegions I tb := Obj.region (setupObj_in h.sub pool_obj)
  have hPn : NoWrap (addrOf poolLabel) 16 := h.link.noWrap hPr
  have p12 : ∀ i < 12, InRange (addrOf poolLabel) 16 (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := (inRange_ofLt hi : InRange (addrOf poolLabel) 12 _)
    exact Nat.lt_of_lt_of_le this (by decide)
  refine (init_step_call (Stp := Stp) (P := PoolInitPre c.rt Si σ c.threads tb off)
    (Q := fun m m' ↦ (∃ σ' p wp, PoolInitPost c.rt Si off σ c.threads m m' σ' p wp ∧ W p) ∧ m'.df = false) hp
    sIc_run sIc_ok sJc_run sJc_ok (hinit σ c.threads)
    (fun m m' hq q hin hqm ↦ by
      obtain ⟨⟨_, _, _, hq⟩, -⟩ := hq
      exact hq.1.1.keptOff q (h.stack (fr hin)).2.1 hqm) (by decide) fnw hpc1 (by rw [e16]; exact hrsp1)
    (fun i hi ↦ hk1 _ (h.stack (fr (inRange_ofLt hi))).1) (by unfold NoWrap at *; omega) (fun i hi ↦ (cold1.image _ hPr).1 i (by omega))
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (h.stk _ (fr hin)).1 ⟨_, hPr, p12 i hi⟩) cold1.once fun m hA ↦ ?_).map
    (fun _ ⟨_, _, h, _⟩ ↦ nomatch h) (fun _ h ↦ h.1) fun s e _ hB ↦ ?_
  all_goals
    have hkm : ∀ {m}, AtSetupCall k 4382 (c.R - 16#64) [.rbx] st1.data m → Kept d m.dmem := fun hA q hq ↦ hA.kept q (hk1 q hq)
    have hsm : ∀ {m}, AtSetupCall k 4382 (c.R - 16#64) [.rbx] st1.data m →
        SameOutside d m.dmem fun q ↦ scratchRet c.m0 (c.S + segRunFrame) q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun hA q hq ↦
      (hA.same q fun h' ↦ hq (.inl (fr (low h')))).trans (hs1' q hq)
    -- the setup's stack is the call's
    have sub : ∀ {m}, AtSetupCall k 4382 (c.R - 16#64) [.rbx] st1.data m → ∀ {q}, scratchRet m Si q → scratchRet c.m0 (c.S + segRunFrame) q := fun hA q hq ↦ by
      refine (stk_iff c d q).1 (wakeSt_stk hF hSi ?_)
      unfold scratchRet at hq
      rw [hA.rsp, e8] at hq
      exact hq
    have stack : ∀ {m}, AtSetupCall k 4382 (c.R - 16#64) [.rbx] st1.data m → SetupStack I Si σ tb line m := fun {m} hA ↦ by
      have hr : rspOf m = c.R - 8#64 := hA.rsp.trans e8
      refine ⟨⟨?_, ?_, fun i hi ↦ hkm hA _ (h.stack (sub hA (inRange_ofLt hi))).1⟩, fun q hq ↦ ⟨(h.stack (sub hA hq)).2.1, h.stk q (sub hA hq)⟩,
        fun l hl i hi hq ↦ h.rt.2.2.2.2.2 l hl i hi (sub hA hq), hA.df.trans (hdf1.trans hdf), ?_⟩
      · rw [hr, hF.fb]; omega
      · rw [hr, hF.fb]; omega
      · rw [hr, hF.fb]; omega
  · obtain ⟨c1, c2⟩ := h.same (hkm hA) (hsm hA)
    exact poolPre_of_cold c1 h.link (stack hA) h.sub c2 h.lt
  obtain ⟨m, pcs⟩ := s
  obtain ⟨m', pce⟩ := e
  obtain ⟨hpcs, hA, hpce, hrspe, ⟨σ', p, wp, hpost, hWp⟩, hdf'⟩ := hB
  replace hA : AtSetupCall k 4382 (c.R - 16#64) [.rbx] st1.data m := hA
  replace hpost : PoolInitPost c.rt Si off σ c.threads m m' σ' p wp := hpost
  replace hdf' : m'.df = false := hdf'
  obtain ⟨c1, c2⟩ := h.same (hkm hA) (hsm hA)
  have su : SetUp I c.rt Si σ σ' tb off line c.threads p wp m m' := .of_post c1 h.link (stack hA) h.sub h.two c2 hpost
  refine ⟨(σ', p, wp), ⟨hpcs, c1, stack hA, hpce, hrspe, su⟩, fun st2 ⟨_, _, ho, hpc2, hrsp2, hmem2, hregs2, hdf2⟩ ↦ ?_⟩
  cases ho
  replace hmem2 : ∀ q, st2.data.dmem.get? q = m'.dmem.get? q := hmem2
  replace hregs2 : ∀ r ∈ [Reg64.rbx], reg st2.data r = reg m' r := hregs2
  replace hdf2 : st2.data.df = m'.df := hdf2
  have em : st2.data.dmem = m'.dmem := ProverAsm.Commit.X64.Keep.dmem_ext hmem2
  have mapM : ∀ {q}, (m.dmem.get? q).isNone → (d.get? q).isNone := fun {q} hq ↦ by
    cases e : d.get? q with
    | none => rfl
    | some _ => exact (not_none ((hkm hA) q (by rw [e]; rfl)) hq).elim
  -- `RtPost`'s frame
  have psame := hpost.1.2.2.2.1
  have hown := hpost.2.2.1
  have scr : ∀ {q}, scratch m Si q → scratch c.m0 (c.S + segRunFrame) q := fun {q} hq ↦ by
    have hb : rspOf c.m0 = c.R + 2440#64 := by show _ = rspOf c.m0 - 2440#64 + 2440#64; rw [BitVec.sub_add_cancel]
    unfold scratch at hq ⊢
    rw [hA.rsp, e8] at hq
    have e1 := hF.wakeSt_toNat hSi
    have h2 := hF.stkBase
    have e2 : rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame) = c.R - BitVec.ofNat 64 (c.S + WalkMem.walkFrame + 8) := by
      show _ = rspOf c.m0 - BitVec.ofNat 64 2440 - _
      rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 2440 + (c.S + WalkMem.walkFrame + 8) = c.S + segRunFrame by unfold segRunFrame; omega]
    have := q.isLt
    rw [e2]
    unfold InRange segRunFrame at *
    rw [BitVec.toNat_sub, e1] at hq
    rw [BitVec.toNat_sub, h2]
    omega
  have low' : ∀ {q}, InRange (c.R - 16#64) 16 q → scratch c.m0 (c.S + segRunFrame) q := fun {q} hq ↦ by
    have h2 := hF.stkBase
    have e2 : rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame) = c.R - BitVec.ofNat 64 (c.S + WalkMem.walkFrame + 8) := by
      show _ = rspOf c.m0 - BitVec.ofNat 64 2440 - _
      rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 2440 + (c.S + WalkMem.walkFrame + 8) = c.S + segRunFrame by unfold segRunFrame; omega]
    have := q.isLt
    unfold scratch InRange at *
    rw [BitVec.toNat_sub, base] at hq
    rw [e2, BitVec.toNat_sub, h2]
    unfold segRunFrame
    omega
  rw [em]
  refine ⟨⟨m, pcs⟩, ⟨m', pce⟩, σ', p, wp, rfl, hWp, hpc2, hrsp2.trans e16, hdf2.trans hdf', ?_, fun o ho ↦ ?_, ?_, hpost.2.1.trans hm, fun q hq ↦ (fresh_of_post hpost hq).imp_right mapM, fun q hq ↦
    (coldSrc_of_post c1 hpost hq).imp_left (Or.imp_right mapM), fun q hq ↦ (scrSrc_of_post c1 hpost hq).imp_left (Or.imp_right mapM), su.std, su.random, ?_⟩
  · exact (hregs2 .rbx (by simp)).trans ((hpost.1.1.1 .rbx (by decide)).trans ((hA.regs .rbx (by simp)).trans hbx1))
  · have ho' := hF.off_toNat ho
    have hs : scratchRet c.m0 (c.S + segRunFrame) (c.R + BitVec.ofNat 64 o) := (stk_iff c d _).1 (hF.win_stk (lo := o) (n := 1) (by omega) (by decide)
      (BarFix.self _))
    have n1 : ∀ {n : Nat} {b : BitVec 64}, b.toNat + n ≤ c.R.toNat → ¬ InRange b n (c.R + BitVec.ofNat 64 o) := fun {n b} hb hin ↦ by
      unfold InRange at hin
      rw [BitVec.toNat_sub, ho'] at hin
      omega
    refine (psame _ fun hx ↦ ?_).trans ((hA.same _ (n1 (by omega))).trans (hs1 _ fun hi ↦ (h.stk _ hs).1 ⟨_, h.it_region, hi⟩))
    rcases hx with hx | hx | hx | hx
    · exact (h.stack hs).2.1 hx
    · unfold scratch at hx
      rw [hA.rsp, e8] at hx
      exact n1 (by rw [hF.wakeSt_toNat hSi]; omega) hx
    · rw [hm] at hx
      refine (h.stk _ hs).1 ?_
      rcases hx with hx | ⟨-, hx⟩
      · exact ⟨_, hPr, hx⟩
      · obtain ⟨o', ho', hin⟩ := inStatics_objs (spawnStatics_eq (tb := tb) ▸ hx)
        exact ⟨_, Obj.region (setupObj_in h.sub (spawn_setup ho')), hin⟩
    · exact not_none (hkm hA _ (h.stack hs).1) hx
  · exact .of_setup Sd c1 h.link h.sub h.two h.lt (stack hA) c2 (fun q hq ↦ ⟨hkm hA _ (h.stack hq).1, (h.stack hq).2.1, h.stk q hq⟩) hpost
  · exact
      { kept := fun q ho hq ↦ hpost.1.keptOff q ho (hkm hA q hq)
        same := fun q hq ↦ by
          refine (psame q fun hx ↦ ?_).trans ((hA.same q fun h' ↦ hq (.inr (.inr (.inl (low' h'))))).trans (hs1 q fun h' ↦ hq (.inr (.inr (.inr (.inr h'))))))
          rcases hx with hx | hx | hx | hx
          · exact hq (.inl hx)
          · exact hq (.inr (.inr (.inl (scr hx))))
          · exact hq (.inr (.inr (.inr (.inl (hm ▸ hx)))))
          · exact hq (.inr (.inl (mapM hx)))
        own := fun q hq ↦ (hown q hq).imp_right mapM
        live := hpost.2.2.2.1
        new := fun b hb hn q hq ↦ (hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b hb hn q hq).imp_right mapM
        hole := fun q hq _ ↦ hpost.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq (c1.hole q hq)
        rt := ⟨hpost.1.2.1, hpost.1.2.2.1, hpost.1.2.2.2.2.2.1⟩ }

/-- **`cold_setup_src`, and std's and the random tables' statics there.** -/
theorem cold_setup_std {Stp : MachineState → Prop} {k : Nat} (hp : NativeRustcX64.Placed code k) (hinit : PoolInitIn Stp c.rt Si tb off)
    (h : ColdSite I c σ tb off line d) (hF : FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (h16 : 8 ≤ c.S + WalkMem.walkFrame)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      (st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        (∀ o < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        ∃ σ' p wp, PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
          (∀ q, PoolMem p wp c.threads st'.data.dmem q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
          (∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
            ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q) ∧
          (∀ q, ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ScrSrc σ d tb line q) ∧
          StdUsable tb st'.data.dmem ∧ RandomStatics st'.data.dmem ∧
          SetupStep c (fun q ↦ PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem)) st :=
  (cold_setup_std_call (Sd := Sd) hp hinit.of_true h hF hal hSi h16 hit hwit hpc hrsp hdf hmem).eventually (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl)
    fun _ _ _ _ _ ⟨_, _, σ', p, wp, _, _, a1, a2, a3, a4, a5, h⟩ ↦ .inr ⟨a1, a2, a3, a4, a5, σ', p, wp, h⟩

/-- **`cold_setup`, and where the scratches' bytes come from** (`ScrSrc`). -/
theorem cold_setup_src {Stp : MachineState → Prop} {k : Nat} (hp : NativeRustcX64.Placed code k) (hinit : PoolInitIn Stp c.rt Si tb off)
    (h : ColdSite I c σ tb off line d) (hF : FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (h16 : 8 ≤ c.S + WalkMem.walkFrame)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      (st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        (∀ o < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        ∃ σ' p wp, PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
          (∀ q, PoolMem p wp c.threads st'.data.dmem q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
          (∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
            ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q) ∧
          (∀ q, ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ScrSrc σ d tb line q) ∧
          SetupStep c (fun q ↦ PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem)) st :=
  (cold_setup_std (Sd := Sd) hp hinit h hF hal hSi h16 hit hwit hpc hrsp hdf hmem).mono fun _ h ↦
    h.imp_right fun ⟨a1, a2, a3, a4, a5, σ', p, wp, b1, b2, b3, b4, b5, _, _, H⟩ ↦ ⟨a1, a2, a3, a4, a5, σ', p, wp, b1, b2, b3, b4, b5, H⟩

/-- **The segments' dispatch sets the pool up, or stops at a named end of `POOL`'s setup** that this run called (`PoolEndIn`): `cold_setup_src` without the source of the scratches' bytes. `hpool`: the setup
of `POOL` returns with the direction flag clear. -/
theorem cold_setup_named {k : Nat} (hp : NativeRustcX64.Placed code k) (hpool : PoolInitEnds c.rt Si tb off)
    (h : ColdSite I c σ tb off line d) (hF : FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (h16 : 8 ≤ c.S + WalkMem.walkFrame)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ PoolEndIn tb off st st' ∨
      (st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        (∀ o < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        ∃ σ' p wp, PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
          (∀ q, PoolMem p wp c.threads st'.data.dmem q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
          (∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
            ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q) ∧
          SetupStep c (fun q ↦ PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem)) st :=
  (eventually_tied (G := PoolEndIn tb off st) ((cold_setup_src (Sd := Sd) hp (hpool.from (s0 := st)) h hF hal hSi h16 hit hwit hpc hrsp hdf hmem).mono
    fun _ h' ↦ h'.symm)).mono fun _ h' ↦ h'.symm.imp_right
    fun ⟨a1, a2, a3, a4, a5, σ', p, wp, b1, b2, b3, b4, _, b6⟩ ↦ ⟨a1, a2, a3, a4, a5, σ', p, wp, b1, b2, b3, b4, b6⟩

/-- **The segments' dispatch sets the pool up**: `cold_setup_named` with the stops as `ColdStop`. -/
theorem cold_setup_df {k : Nat} (hp : NativeRustcX64.Placed code k) (hpool : PoolInitEnds c.rt Si tb off)
    (h : ColdSite I c σ tb off line d) (hF : FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (h16 : 8 ≤ c.S + WalkMem.walkFrame)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ ColdStop st' ∨
      (st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        (∀ o < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        ∃ σ' p wp, PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
          (∀ q, PoolMem p wp c.threads st'.data.dmem q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
          (∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
            ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q) ∧
          SetupStep c (fun q ↦ PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem)) st :=
  (cold_setup_named (Sd := Sd) hp hpool h hF hal hSi h16 hit hwit hpc hrsp hdf hmem).mono fun _ h' ↦ h'.imp_left PoolEndIn.coldStop
/-- **The segments' dispatch sets the pool up**: `cold_setup_df`, on a host where each step keeps the direction flag. -/
theorem cold_setup {k : Nat} (hp : NativeRustcX64.Placed code k) (hdk : DfKept) (hpool : PoolInitSpec c.rt Si tb off)
    (h : ColdSite I c σ tb off line d) (hF : FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (h16 : 8 ≤ c.S + WalkMem.walkFrame)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ ColdStop st' ∨
      (st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        (∀ o < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        ∃ σ' p wp, PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
          (∀ q, PoolMem p wp c.threads st'.data.dmem q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
          (∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
            ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q) ∧
          SetupStep c (fun q ↦ PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem)) st :=
  cold_setup_df (Sd := Sd) hp (.of_spec hdk hpool) h hF hal hSi h16 hit hwit hpc hrsp hdf hmem

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.cold_setup_std_call
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.cold_setup_df
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.cold_setup
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.cold_setup_src
