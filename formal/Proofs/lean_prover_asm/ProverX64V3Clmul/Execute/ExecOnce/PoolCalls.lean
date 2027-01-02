module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceSeed
import all ProverX64V3Clmul.Execute.ExecOnce.OnceCalls
public import ProverX64V3Clmul.Execute.ExecOnce.PoolRestart
import ProverAsm.Contract.Prove.WarmRestart
import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OncePost
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Model.End.ReprBare
import ProverAsm.Model.End.WitnessName
import ProverX64V3Clmul.Execute.ExecOnce.PlanSrc
import ProverX64V3Clmul.Execute.WalkMem.InsPlan
import ProverAsm.Model.End.PlanFacts
import ProverAsm.Heavy

/-!
# `execute_once` from its call to that of the interpreter, with the pool named (x86-64)

The walk of main, for names with `PoolOf W`: the pool at the call of `segments::run` or `walk::<Mem>` is in `W`, if there is one. The premises are that so is the one at the call of `execute_once` (`hm0`), and that `Plan::new`'s setup gives an address in `W` (`hW`, from
`PoolEnds.on` for the set of an execution).

- `planPool`, `poolVocab`: the walk's names up to 381 and after it, with `PoolOf W`;
- `pool_drop`: the state at 381 without the fact, for `hist_restart`; `pool_restart` puts it back at the restated entry;
- `calls_of_entry_pool`, `calls_real_pool`, **`seed_run_pool`**: main's theorems with it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute
open ProverAsm.Model.End
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.WalkMem (InsMatch)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdrAt)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)
open LeanVM.Parameters (E)
open ProverAsm.Statement (Input ValidInput SliceAt)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.End.Repr (shimRepr shimRepr_bare)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.DispKit (PoolEndsOf)

public section

/-- `execute_once`'s names have `POOL`. -/
theorem onceVocab_whole_pool [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem} : HasPool (onceVocab tb cell off σs ms w0).whole := HasPool.whole (HasPool.tabled readyVocab_pool)

theorem planVocab_pool [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem} {σ : RtState} {H : BitVec 64 → Prop} {m : MachineData}
    {h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)} : HasPool (planVocab tb cell off σs ms w0 σ H m h0) := fun h q hq ↦
  let ⟨⟨_, h1, _, _, h4⟩, _, _⟩ := h
  (h4.held q).2 (.inl (.inl (onceVocab_whole_pool h1 q hq)))

end

@[expose] public section

/-- The walk's names up to the dispatch, with the pool in `W`. -/
abbrev planPool [Host] (W : BitVec 64 → Prop) (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (w0 : DataMem) (σ : RtState) (H : BitVec 64 → Prop) (m : MachineData)
    (h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)) : ExecVocab := (planVocab tb cell off σs ms w0 σ H m h0).pooled planVocab_pool W

/-- The walk's names after the dispatch, with the pool in `W`. -/
abbrev poolVocab [Host] (W : BitVec 64 → Prop) (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (w0 : DataMem) (σ : RtState) (H : BitVec 64 → Prop) (m : MachineData)
    (h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)) (w : DataMem) : ExecVocab := (callVocab tb cell off σs ms w0 σ H m h0 w).pooled (topoVocab_pool onceVocab_whole_pool) W

end

public section

section
variable [Host] {V : ExecVocab} {hV : HasPool V} {W : BitVec 64 → Prop} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr} {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {k nc : Nat} {hs : List (Nat × List RHint)} {M F : DataMem → Prop} {D R : BitVec 64 → Prop} {bl' E : List Region}
  {g : Nat → BitVec 64} {ph : Nat → PartHdr} {st : MachineState}

/-- **The link of the walk's names to a dispatch, with the pool**, for a step to a memory where the pool is in `W`. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.PlanJob.HeldLink.pooled {V' : ExecVocab} {X Hq : BitVec 64 → Prop} {r : RtState} {d : MachineData} (h : PlanJob.HeldLink V.Sh V' rt X r d Hq) :
    PlanJob.HeldLinkOf (PoolOf W) (V.pooled hV W).Sh V' rt X r d Hq :=
  let ⟨h1, H1, h2, h3, h4⟩ := h
  ⟨h1, H1, h2, h3, fun r' d' H' W' hQ hw a b ↦ let ⟨Hq', g1, g2⟩ := h4 r' d' H' W' hw a b; ⟨Hq', ⟨g1, hQ⟩, g2⟩⟩

/-- `PlanSite` does not read the names. -/
theorem PlanSite.names {V' : ExecVocab} {Stp : MachineState → Prop} {tb cell : BitVec 64} {off St Sp Sd : Nat} {σe : RtState} (h : PlanSite Stp rt (onceCall V rt S σ H program m) σe tb cell off St Sp Sd) :
    PlanSite Stp rt (onceCall V' rt S σ H program m) σe tb cell off St Sp Sd where
  img := ⟨h.img.here, h.img.fixed⟩
  lab := { table := h.lab.table, lcpi := h.lab.lcpi, res := h.lab.res, vec := h.lab.vec, tmpl := h.lab.tmpl, pool := h.lab.pool, align := h.lab.align }
  plan := ⟨h.plan.consts, h.plan.area, h.plan.got⟩
  vt := h.vt
  vtNw := h.vtNw
  roomT := h.roomT
  roomP := h.roomP
  topo := h.topo
  pool := h.pool
  flag := h.flag
  roomD := h.roomD
  budget := h.budget
  drain := h.drain
  lone := h.lone
  clos := h.clos

/-- The fact at a state of the walk. -/
theorem poolOf_planDone (hP : PlanDone k (onceCall (V.pooled hV W) rt S σ H program m) nc hs M D bl' g st) : PoolOf W st.data.dmem := by
  obtain ⟨σ', hr⟩ := hP.at'.p.rt
  obtain ⟨⟨r, H', e, rfl, -, -, ⟨h3, -⟩, h5⟩, -⟩ := id hr.at'
  exact h3.2.step fun q hq ↦ h5 q (.inr (.inl (.inl (hV h3.1 q hq))))

/-- **The state at 381 without the fact.** -/
theorem pool_drop (h : ExecuteOncePre (V.pooled hV W) Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m) (hP : PlanDone k (onceCall (V.pooled hV W) rt S σ H program m) nc hs M D bl' g st)
    (hx : PlanParts R (onceCall (V.pooled hV W) rt S σ H program m) nc hs M D bl' g E F ph) :
    PlanDone k (onceCall V rt S σ H program m) nc hs M D bl' g st ∧ PlanParts R (onceCall V rt S σ H program m) nc hs M D bl' g E F ph := by
  have hs : SameEntry (onceCall (V.pooled hV W) rt S σ H program m) m.dmem := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨hs.planDone (rt' := plainRt rt V.Sh) (fun q hq ho ↦ ?_) hP fun σ' hr ↦ ?_, hs.planParts (rt' := plainRt rt V.Sh) hx⟩
  · have hq : InRange (rspOf m) 8 q := hq
    have hsc : scratchRet m (S + frameSize) q := by
      obtain ⟨s1, s2, -⟩ := h.rt.1
      unfold scratchRet InRange at *
      unfold frameSize at *
      bv_omega
    exact ho.elim (h.rt.2.2.2.1 q hsc) fun hx ↦ (h.shared.2 q (hx.resolve_right id)).1 hsc
  · obtain ⟨⟨r, H', e, rfl, h1, h2, ⟨h3, h4⟩, h5⟩, h6⟩ := hr
    exact ⟨⟨r, H', e, rfl, h1, h2, ⟨h3.1, h4⟩, h5⟩, h6⟩

end

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem}
  {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr} {rt : Runtime} {S n : Nat}
  {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}
  {k St Sp Sd : Nat} {Stp Cs : MachineState → Prop}

/-- **`calls_of_entry_at` with the pool named**: at the call of the interpreter the pool is in `W`, if there is one, if so is the one at the entry (`hm0`) and a new one (`hW`). -/
theorem calls_of_entry_pool (Q : MachineData → VecHdr → List Region → Prop) (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    {W : BitVec 64 → Prop} (hm0 : PoolOf W m.dmem) (hW : PoolUninit ms.dmem → PoolEndsOf W Stp rt tb off)
    (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hP : ProgramLaws PR) (hN : NameLaw PR)
    (hSeg : ∀ V w, SameOutside m.dmem w InTopo →
      ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      ∃ hk wb lq ops, Q { m with dmem := w } hk wb ∧
        EntrySeg (onceCall V rt S σ (HeldMem σ H) program { m with dmem := w })
          (program.decoded.compiled program.decoded.hints) program.decoded.witness wb hk lq ops)
    (hmf : program.decoded.mainFrame < maxCells) (hnm : (program.decoded.witness.map (·.1)).Nodup)
    (hset : PlanJob.StartStopsAt ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms m.dmem) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt S σ H program m h.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q) (hI : ImageHere proveImage n σ tb off m)
    (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) S) (hnew : ∀ Sh, ExecErrorNewAllocSpec (plainRt rt Sh) S)
    (htls : TlsGetAddrSpec rt S tb) (L : ∀ Sh, OnceLib (plainRt rt Sh) S)
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program { m with dmem := w })) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (w : DataMem) (T : Nat) (hk : VecHdr) (wb : List Region),
      ExecuteOncePre (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x
          program bl seg { m with dmem := w } ∧
        TopologyAt T w ∧ T < 2 ^ 64 ∧ SameOutside m.dmem w InTopo ∧
        Q { m with dmem := w } hk wb ∧
        EntryLive (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program { m with dmem := w }) ∧
        EoLabs (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program { m with dmem := w }) ∧
        AtCalls k (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) rt S σ (HeldMem σ H) program
            { m with dmem := w }) (program.decoded.compiled program.decoded.hints)
          program.decoded.witness wb x.prog x.input.word0 x.input.word1 seg st) ⟨m, Host.addrOf k⟩ := by
  have hXS : ∀ q, StatByte tb q ∨ OwnThread tb cell off q → ImgRw tb q := fun q hq ↦ hq.elim stat_image (hXO q)
  have hXT : ∀ q, InTopo q → ImgRw tb q := fun q hq ↦
    hXS q (.inl (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hq))
  have h1 := (h.preVocab hX).pooled (hV := planVocab_pool) hm0
  obtain ⟨ctrl, N, hM, hrun⟩ := dispatch_of_entry_of (V := planPool W tb cell off σs ms w0 σ H m h.histPre) (σs := σs) (ms := ms) hW (fun _ _ _ h ↦ h.2) hpl h1 hsp hv hO hP hN hmf hnm hset
    (fun _ _ _ hs hc ↦ Classical.byContradiction fun hn ↦ hn (topoCold_of (hs.1.2.1 hn) hc)) hcs hst hD.names
    (hfmt _) (hnew _) htls (L _) fun r Hq Lb d b1 b2 b3 ↦ (heldLink_topo hI h.histPre hX hXS rfl rfl b1 b2 b3.1).pooled
  refine hrun.bind fun s2 a2 ↦ ?_
  rcases a2 with a2 | ⟨g, b1, E, ph, M, T, hx, hp, hT, ht⟩
  · exact .done _ (.inl a2)
  have hst2 := poolOf_planDone hp
  obtain ⟨hq1, hq2⟩ := pool_drop h1 hp hx
  obtain ⟨h2', ht2, hout, hsame, hp2', hx2'⟩ := hist_restart h hI hX hXT hq1 hq2 hT ht
  obtain ⟨h2, hp2, hx2⟩ := pool_restart (hV := topoVocab_pool onceVocab_whole_pool) h2' hp2' hx2' (poolOf_topo hm0 hout fun q hq hx ↦
    obj_disjoint hI.link (setupObj_in hI.sub (o := .static (poolLabel, 16)) (by decide +kernel)) (setupObj_in hI.sub (o := .static (topologyLabel, 24)) (by decide +kernel)) nofun hq hx) hst2
  have hro := reads_off h1
  have hbl : bl = programBlocks m.dmem (reg m .rsi) := h.prog.2.2
  have hbl2 : bl = programBlocks (atTopo m s2.data.dmem).dmem (reg m .rsi) := h2.prog.2.2
  have hcnt : (program.decoded.hints.flatMap (·.2)).length < 2 ^ 32 := (seed_sizes hsp hv hmf).1
  -- the hints of the lists, at the first call's pointers
  have hlq : HintsAt (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre (atTopo m s2.data.dmem).dmem) rt S σ
      (HeldMem σ H) program (atTopo m s2.data.dmem)) (atTopo m s2.data.dmem).dmem
      (program.decoded.compiled program.decoded.hints)
      (hintPtr (onceCall (planPool W tb cell off σs ms w0 σ H m h.histPre) rt S σ (HeldMem σ H) program m) ctrl N) := fun j hj i hi ↦ by
    have h3 := (PlanJob.hint_vec (c := onceCall (planPool W tb cell off σs ms w0 σ H m h.histPre) rt S σ (HeldMem σ H) program m) hM hj).2.2.2.2 i hi
    have h4 := hintIn_same h3 (d' := (atTopo m s2.data.dmem).dmem) fun q hq ↦ hsame.same q (hro.own q hq)
    have e : (fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q) =
        ProgIn (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre (atTopo m s2.data.dmem).dmem) rt S σ
          (HeldMem σ H) program (atTopo m s2.data.dmem)) :=
      funext fun q ↦ congrArg (fun b ↦ InRange (reg m .rsi) 216 q ∨ InRegions b q) hbl2
    rw [← e]
    exact h4
  obtain ⟨hk, wb, lq', ops, hb, hS⟩ := hSeg _ _ hout h2
  have hl : EoLabs (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre (atTopo m s2.data.dmem).dmem) rt S σ (HeldMem σ H) program
      (atTopo m s2.data.dmem)) := ⟨hsame.area.mpr hD.lab.table, hsame.area.mpr hD.lab.lcpi⟩
  have hc := calls_of_shared (R := fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q)
    (c0 := onceCall (planPool W tb cell off σs ms w0 σ H m h.histPre) rt S σ (HeldMem σ H) program m) (ctrl := ctrl) (N := N) hpl h2 hsp hv hS
    hmf (L _) hl hte (henv _ hout h2)
    (namesOk_of_shared h2 hP) rfl hlq
    (fun d hd ↦ listsAt_events hM (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
      (Nat.lt_of_le_of_lt (hmFold_fits hcnt) (by decide))) hd.ev) hx2 hp2
  exact hc.mono fun s3 a3 ↦ a3.elim (fun a3 ↦ .inl (hset.alloc _ a3)) fun a3 ↦
    .inr ⟨(atTopo m s2.data.dmem).dmem, T, hk, wb, h2, ht2, hT, hout, hb, hS.live, hl, a3⟩

end

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 w : DataMem}
  {σ r : RtState} {m m2 : MachineData} {H Hq X W : BitVec 64 → Prop} {F0 : HeapBlock → Prop} {rt : Runtime}

/-- **`calls_real` with the pool named.** -/
theorem calls_real_pool {Wp : BitVec 64 → Prop} {h0 : HistPre ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0} {S T k : Nat}
    {program : ProverAsm.Model.Shim.Program} {cp : Compiled} {wit : List (String × List (List E))} {wb : List Region}
    {pr : LeanVM.Semantics.LeanIsaProgram} {v0 v1 : E} {seg : Bool} {st : MachineState} (hT : TopologyAt T w)
    (hro : ∀ p, InRegions segRunImageRegions p → ¬ W p ∧ ¬ InRange (addrOf topologyLabel) topoBytes p)
    (hgot : ∀ r ∈ segRunImageRegions, GotApart r.1 r.2)
    (hEW : ∀ q, EntryWr tb cell off σs ms w0 σ H m F0 q → W q)
    (hlive : ∀ b ∈ σ.live, Apart b.1 b.2 (rspOf m2 - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (he : Entry (onceCall ((topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w).pooled (topoVocab_pool onceVocab_whole_pool) Wp) rt (S + segRunFrame)
      σ (HeldMem σ H) program m2))
    (hI : ImageHere proveImage (S + segRunFrame + frameSize) σ tb off m2)
    (hfix : ∀ q, InRegions proveImage.fixed q → ¬ (view σ (HeldMem σ H) fun _ ↦ False).own q)
    (hvec : ∀ q, InRange (reg m2 .r9) 24 q → ¬ InRegions proveImage.fixed q)
    (h : AtCalls k (onceCall ((topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w).pooled (topoVocab_pool onceVocab_whole_pool) Wp) rt (S + segRunFrame)
      σ (HeldMem σ H) program m2) cp wit wb pr v0 v1 seg st) :
    ∃ r t Hq, ((topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w).pooled (topoVocab_pool onceVocab_whole_pool) Wp).Sh.At r st.data.dmem Hq ∧
      RealCall k (onceCall ((topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w).pooled (topoVocab_pool onceVocab_whole_pool) Wp) rt (S + segRunFrame)
        σ (HeldMem σ H) program m2) cp wit wb pr v0 v1 rt S T W
        (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m F0) S T r t st.data R bl ∧
          (EntryTight (onceCall ((topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w).pooled (topoVocab_pool onceVocab_whole_pool) Wp) rt (S + segRunFrame) σ (HeldMem σ H) program m2) cp wit →
            TightAt R (planNew cp wit).1 pr (planNew cp wit).1.streams st.data)) seg r Hq t st := by
  obtain ⟨d0, pb, σ', bl, a1, a2, ⟨⟨B, hrt⟩, hkeep, hsame, hreads, hlinks⟩, a3, a5, ⟨vh, a6, a7⟩, a4⟩ := h
  obtain ⟨r, Hq, t, b1, b2, b3, hv⟩ := rtOpen_call a2 fun _ _ hh ↦ topo_table hh.1
  have hp : ∀ {W' : BitVec 64 → Prop}, (∀ q, W' q → W q) → PoolIn (topoEnv W') r (S + segRunFrame) T bl st.data := fun hW ↦
    poolIn_of b2.1 hT b3 a3 fun p hp ↦ ⟨fun hx ↦ (hro p hp).1 (hW p hx), (hro p hp).2⟩
  refine ⟨r, t, Hq, b2, d0, pb, bl, a1, fun b hb ↦ ⟨b1.real.sub b (a5 b hb).1, (a5 b hb).2⟩, ⟨vh, a6, hv ▸ a7⟩, ?_⟩
  cases seg with
  | false => exact ⟨a4.1, a4.2.1, a4.2.2.1 rfl b1 (hp fun _ h ↦ h), a4.2.2.2⟩
  | true =>
    have P := a4.2.1 rfl b1 (hp fun _ h ↦ h)
    refine ⟨a4.1, fun W' hW ↦ a4.2.1 rfl b1 (hp hW), ?_, a4.2.2⟩
    obtain ⟨⟨H1, h1, -, -, h4⟩, hw, hX⟩ := id b2.1
    obtain ⟨h1', -⟩ := h1
    obtain ⟨Ha, Hb, hr, ⟨t', ht', hHb, hoff⟩, hap, hH⟩ := id h1'
    obtain rfl : t' = t := Hints.dlog_unique ht' b1.table fun _ _ ↦ rfl
    have held : ∀ q, Ha q → HeldMem r H1 q := fun q hq ↦ .inl ((hH q).mpr (.inl hq))
    have hHq : ∀ q, Ha q → Hq q := fun q hq ↦ h4.held_mono (d := { m with dmem := st.data.dmem }) (held q hq)
    have stk : ∀ q, scratchRet st.data (S + segRunFrame) q → ¬ InRegions (imageRegions proveImage tb) q := fun q hq ↦
      hI.stk q (he.ok.scratch_sub a1.rsp hq)
    have here : ImageHere proveImage (S + segRunFrame) r tb off st.data := by
      refine imageHere_at (V' := histVocab ((readyVocab tb cell off σs ms).tabled w0).whole (whole_stable _) σ H m F0 h0)
        (hQ := fun h hd p hp ↦ (h p hp).trans (hd p hp)) hI
        (fun q hq hh ↦ hfix q hq (.inr (.inl (.inl hh)))) (hv ▸ hrt) b2.1 hkeep (fun q ⟨g, hg, hq⟩ ↦ ?_) stk
      exact hsame (fixed_area he hI hfix hg (Nat.zero_lt_of_lt hq)) q hq
    -- the shared memory is the walk's runtime's, and no byte that the call only reads is
    have own : ∀ q, Hq q → σ'.own q := fun q hq ↦ (b3 q hq).2
    have plan : ∀ q, InRange (reg st.data .rsi) 8 q → ¬ σ'.own q ∧ GotApart q 1 := fun q hq ↦ by
      obtain ⟨-, -, w3, w4⟩ := win_safe he hrt a1.rsp hkeep (o := 600) (n := 8) (by decide) (by decide) (by decide)
      rw [a1.rsi] at hq
      exact ⟨(w4 q hq).1, got_byte w3 hq⟩
    have image : ∀ q, InRegions segRunImageRegions q → ∀ q', HeldMem r H1 q' → q' ≠ q := fun q hq q' hq' e ↦
      (hro q hq).1 (hEW q (e ▸ h4.grow q' hq'))
    have offPool : ∀ {R : BitVec 64 → Prop}, (∀ q, R q → ¬ σ'.own q ∧ GotApart q 1) → ∀ q, Ha q → ¬ CallRo R st.data q := fun hreads q hq hx ↦ by
      rcases hx with hx | hx | hx
      · exact image q hx q (held q hq) rfl
      · exact (hreads q hx).1 (own q (hHq q hq))
      · exact (plan q hx).1 (own q (hHq q hq))
    have ro : ∀ {R : BitVec 64 → Prop}, (∀ q, R q → ¬ σ'.own q ∧ GotApart q 1) →
        ∀ q, CallRo R st.data q → GotApart q 1 ∧ ¬ InRegions (setupImage.writable ++ setupImage.cells tb) q := fun hreads q hx ↦ by
      have up : InRegions (setupImage.writable ++ setupImage.cells tb) q → ImgRw tb q := fun ⟨g, hg, hin⟩ ↦ ⟨g, (List.mem_append.1 hg).elim
        (fun hg ↦ List.mem_append_left _ (setup_sub_prove.writable hg)) (fun hg ↦ by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
          exact List.mem_append_right _ (List.mem_map.2 ⟨l, setup_sub_prove.locals hl, rfl⟩)), hin⟩
      rcases hx with hx | hx | hx
      · obtain ⟨g, hg, hin⟩ := id hx
        exact ⟨got_byte (hgot g hg) hin, fun hw ↦ image q hx q (.inl (image_shared hI.loader.scratch h1' (up hw))) rfl⟩
      · exact ⟨(hreads q hx).2, fun hw ↦ (hreads q hx).1 (own q (hX q (up hw)).1)⟩
      · exact ⟨(plan q hx).2, fun hw ↦ (plan q hx).1 (own q (hX q (up hw)).1)⟩
    refine ⟨⟨Ha, hr, fun q hq ↦ ⟨(b3 q (hHq q hq)).1, fun hx ↦ a3 q hx (b3 q (hHq q hq)).2, fun hx ↦ hap q hq ((hHb q).mpr hx),
      offPool hreads q hq, h4.grow q (held q hq)⟩⟩, fun q hq ↦
      have ho := hoff q ((hHb q).mpr hq)
      ⟨ho.1, ho.2.1, ho.2.2, b1.stack q hq⟩, here, fun q hq hx ↦ ?_, topoIs_at hw hT, fun q hq ↦ ?_, hlinks, ro hreads⟩
    rotate_left
    · -- the plan's first word is in the function's frame, which is none of the runtime's and in no block
      have hq : InRange (reg st.data .rsi) 8 q := hq
      rw [a1.rsi] at hq
      have hs := frame_stk he (o := 600) (n := 8) (by decide) hq
      have own : ¬ σ'.own q := fun ho ↦ he.ok.not_scratchRet_of_heapish (hrt.own q ho) hs
      refine ⟨fun hx ↦ own (b3 q (h4.held_mono (d := { m with dmem := st.data.dmem }) (.inl ((hH q).mpr (.inr ((hHb q).mpr hx)))))).2, ?_⟩
      rintro ⟨o, ho, hx⟩
      rcases List.mem_append.1 ho with ho | ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        have obj : ∀ {o n : Nat}, o + n ≤ 600 ∨ 608 ≤ o ∧ o + n ≤ frameSize + 8 → InRange ((onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0
            h0 (ImgRw tb) w) rt (S + segRunFrame) σ (HeldMem σ H) program m2).fr.base + BitVec.ofNat 64 o) n q → False := fun h1 h2 ↦
          frame_two he (o := 600) (n := 8) (by decide) h1 hq h2
        rcases ho with rfl | rfl | rfl | rfl
        · have hx : InRange (reg st.data .rdi) 104 q := hx
          rw [a1.rdi] at hx
          exact obj (o := 216) (.inl (by decide)) hx
        · have hx : InRange (reg st.data .rdx) 768 q := hx
          rw [a1.rdx] at hx
          exact obj (o := 1496) (.inr (by decide)) hx
        · have hx : InRange (reg st.data .rcx) 288 q := hx
          rw [a1.rcx] at hx
          exact obj (o := 808) (.inr (by decide)) hx
        · have hx : InRange (reg st.data .r8) 24 q := hx
          rw [a1.r8] at hx
          exact stk_apart he he.vec.2.2.1 he.vec.2.1 hs hx
      · have hl : o ∈ r.live := (P.live o ho).1
        by_cases hm : Meets Hq o
        · refine own ?_
          rw [hv]
          exact .inr (.inl (.inr ⟨o, hl, hm, hx⟩))
        · have hvl : o ∈ σ'.live := by
            rw [hv]
            exact mem_view.2 ⟨hl, hm⟩
          rcases (hrt.live o).1 hvl with hb | hb
          · obtain ⟨i, hi, rfl⟩ := range_exists hx
            exact he.ok.not_scratchRet_of_heapish (SegRun.Fr.heapish_handed (hrt.handed o hb) i hi) hs
          · exact stk_apart he (Apart.symm' (hlive o (mem_view.1 hb).1)) (b1.pre.2.2.1.2.2 o hl).2.1 hs hx
    obtain ⟨g, hg, hin⟩ := hq
    have writable : InRegions (proveImage.writable ++ proveImage.cells tb) q → False := fun hq ↦ a3 q hx (b3 q (hX q hq).1).2
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · have hg := setup_sub_prove.fixed hg
        have fr : ∀ {o n : Nat}, o + n ≤ frameSize + 8 → InRange ((onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0
            (ImgRw tb) w) rt (S + segRunFrame) σ (HeldMem σ H) program m2).fr.base + BitVec.ofNat 64 o) n q → False := fun ho hq ↦
          hI.stk q (frame_stk he ho hq) ⟨g, fixed_region hg, hin⟩
        obtain ⟨o, ho, hq⟩ := hx
        rcases List.mem_append.1 ho with ho | ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl
          · have hq : InRange (reg st.data .rdi) 104 q := hq
            rw [a1.rdi] at hq
            exact fr (o := 216) (by decide) hq
          · have hq : InRange (reg st.data .rdx) 768 q := hq
            rw [a1.rdx] at hq
            exact fr (o := 1496) (by decide) hq
          · have hq : InRange (reg st.data .rcx) 288 q := hq
            rw [a1.rcx] at hq
            exact fr (o := 808) (by decide) hq
          · have hq : InRange (reg st.data .r8) 24 q := hq
            rw [a1.r8] at hq
            exact hvec q hq ⟨g, hg, hin⟩
        · exact ((here.image g (fixed_region hg)).2 q hin).2 o (P.live o ho).1 hq
      · exact writable ⟨g, List.mem_append_left _ (setup_sub_prove.writable hg), hin⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact writable ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨l, setup_sub_prove.locals hl, rfl⟩), hin⟩

end

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem}
  {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {rt : Runtime} {S n : Nat} {H : BitVec 64 → Prop}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {k St Sp Sd : Nat}
  {Stp Cs : MachineState → Prop}

/-- **`seed_run_at` with the pool named** (`calls_of_entry_pool`). -/
theorem seed_run_pool {wb : List Region} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ H x
      program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    {W : BitVec 64 → Prop} (hm0 : PoolOf W m.dmem) (hW : PoolUninit ms.dmem → PoolEndsOf W Stp rt tb off)
    (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hP : ProgramLaws shimRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    (hwl : ∀ b ∈ wb, b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live ∧ b ∉ onceBuf m)
    (hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) →
      WitSrc wb w program.decoded.witness (witWe (onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })))
    (hmf : program.decoded.mainFrame < maxCells) (hnm : (program.decoded.witness.map (·.1)).Nodup)
    (hset : PlanJob.StartStopsAt ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms m.dmem) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off
      St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q) (hI : ImageHere proveImage n σ tb off m)
    (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame))
    (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame))
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ InRegions proveImage.fixed q) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (w : DataMem) (T : Nat) (r : RtState) (t : Option Hints.GPowHdr)
      (Hq : BitVec 64 → Prop), SameOutside m.dmem w InTopo ∧ TopologyAt T w ∧
        (poolVocab W tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq ∧
        programBlocks w (reg m .rsi) = programBlocks m.dmem (reg m .rsi) ∧
        ExecuteOncePre (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg
          { m with dmem := w } ∧
        EntryLive (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) ∧
        EoLabs (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) ∧
        RealCall k (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H)
            program { m with dmem := w }) (program.decoded.compiled program.decoded.hints) program.decoded.witness
          wb x.prog x.input.word0 x.input.word1 rt S T
          (HeapByte Z σ0 m0) (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
            TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) seg r Hq t st) ⟨m, Host.addrOf k⟩ := by
  -- a byte of the entry that is in a block, or in a caller's object, is none of `TOPOLOGY`'s
  have htop : ∀ q, InTopo q → HeldMem σ H q := fun q hq ↦
    .inl (hX q (stat_image (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩))).1
  refine (calls_of_entry_pool (fun _ _ wb' ↦ wb' = wb) hpl h hsp hm0 hW hv hO hP shimRepr_name
    (fun V w hout h2 ↦ ?_) hmf hnm hset hcs hst hD hX hXO hI hfmt hnew htls L hte henv).mono fun st a ↦ a.imp_right
      fun ⟨w, T, hk, _, h2, hT, _, hout, e, hlv, hlb, a⟩ ↦ ?_
  · have keep : ∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q := fun q hq ↦ hout q fun hx ↦ hq (htop q hx)
    have hr9 := obj_area (h.preVocab hX) (o := (reg m .r9, 24)) (by simp [onceWr]) (Nat.succ_pos _)
    have hbuf : onceBuf { m with dmem := w } = onceBuf m := by
      obtain ⟨hk, hvk, -⟩ := h.vecHdr
      refine (onceBuf_hdr (m := { m with dmem := w }) (Hints.VecHdrAt.of_agree hvk fun q hq ↦ ?_)).symm.trans (onceBuf_hdr hvk)
      obtain ⟨j, hj, rfl⟩ := range_exists hq
      exact keep _ fun hx ↦ hr9.2.2.2 j hj (.inr (.inl (.inl hx)))
    obtain ⟨hk, lq, ops, hS⟩ := entrySeg_blocks h2 hsp hv hO hCl hC hP hlive hvec (fun b hb ↦ ⟨(hwl b hb).1, hbuf ▸ (hwl b hb).2⟩) (hws V w keep)
    exact ⟨hk, wb, lq, ops, rfl, hS⟩
  · obtain ⟨r, t, Hq, b1, b2⟩ := calls_real_pool (m2 := { m with dmem := w }) hT (topoRo_of h2 hC fun _ h ↦ h) hC.got (fun q hq ↦ entryWr_heap h hq) hlive (entry_of_shared h2 hsp hv hO hP shimRepr_name).1
      (imageHere_topo hD.img.here (by decide +kernel) hout fun q hq ↦ ((ExecVocab.Sh _).off h2.shared.1 q (ExecVocab.topology _ h2.shared.1 q hq)).1)
      (fun q hq ↦ (hD.img.fixed q hq).1) hvi a
    exact ⟨w, T, r, t, Hq, hout, hT, b1, h2.prog.2.2.symm.trans h.prog.2.2, h2, hlv, hlb, e ▸ b2.monoD fun _ _ h3 ↦
      ⟨h3.1, h3.2 (.of_sums (shimRepr_bare h2.prog) (hsp.sums hv))⟩⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.calls_of_entry_pool
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.seed_run_pool
