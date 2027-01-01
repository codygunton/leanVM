module

public import Elf.MemMono
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Run
public import Elf.X64.Sym.Types
public import Elf.X64.Sym.Walk
public import ProverAsm.FieldLanes.X4
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.FixupsOk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Segments.OverFrom
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Observe
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Runtime.X64.CallR
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Calls
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Env
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Walks
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOff
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadA
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopA
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Moved
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.Frame

/-!
# `segments::run`'s tail (x86-64): a test and its free

`TSite`: what every step of the tail uses of its start `me`: `Sofar`, the callees' environment, the
result's and the `Mem`'s table's addresses in the frame, the blocks `F` the tail frees, in order,
each the function's, no block twice; and the bytes `K` a later cut reads, in the objects or in live blocks not freed.

- `opt_free`: a walk of the shapes `atSp` and `freeSp`: the block freed or nothing to free, on to `i`,
  the bytes `K` and a callee-saved register kept;
- `vec_free`: the same for a `Vec` whose header the frame holds.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.KeccakGkr (apart_of_pairwise not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meets callsTo leaf_pc cond1 cZ cZ_eval not_mem_of_prefix ofNat_eq_zero)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
@[expose] public section
/-- **What the tail's steps use of its start `me`.** -/
structure TSite [Host] (c : Ctx) (σ : RtState) (me : MachineData) (lv : List Region)
    (tb : Option GPowHdr) (F : List Region) (K : BitVec 64 → Prop) : Prop where
  placed : Placed code c.k
  layout : Layout c
  free : FreeSpec c.rt (c.S + WalkMem.walkFrame)
  sofar : Sofar c σ lv tb me.dmem
  env : RunEnv c σ tb me.dmem
  res : WordAt me.dmem (c.R + 320#64) 8 c.res.toNat
  gslot : WordAt me.dmem (c.R + 656#64) 8 (c.ma + 48#64).toNat
  sub : ∀ x ∈ F, x ∈ lv
  nodup : F.Nodup
  keep : ∀ p, K p → InRegions (objRegions c) p ∨ ∃ x ∈ σ.live, x ∉ F ∧ InRange x.1 x.2 p
end
public section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv ds F : List Region} {tb : Option GPowHdr}
  {me : MachineData} {m1 : MachineData} {X : BitVec 64 → Prop} {K : BitVec 64 → Prop} {b : Region}
/-- The walks' environment at `st`, calls returning to `i`. -/
@[expose] def envAt (c : Ctx) (m : MachineData) (i : Nat) : Env :=
  tEnv c m (Host.addrOf (c.k + i)).toBitVec
/-- A callee's stop through a call's target. -/
theorem callAt_ok {env : Env} {k i : Nat} {t : Sym} {l : Label} {st : MachineState}
    (h : Stop.Ok env k st (.callAt t i)) (ht : t.eval env = (Kraken.label! l).toBitVec) :
    st.pc = Kraken.label! l ∧ retOf st.data = Host.addrOf (k + i) := by
  refine ⟨?_, h.2⟩
  rw [h.1, ht]
  simp
/-- The blocks given back are the function's. -/
theorem TSite.ds_lv (S : TSite c σ me lv tb F K) (hp : ds <+: F) : ∀ x ∈ ds, x ∈ lv :=
  fun x hx ↦ S.sub x (hp.subset hx)
/-- **At a machine of the run**: the environment and the walks' state. -/
theorem TSite.start (S : TSite c σ me lv tb F K) (hp : ds <+: F) {m : MachineData}
    (D : TRun c σ X me ds σ' m) (ret : BitVec 64) :
    (tEnv c m ret).WFRo ∧ Match (tEnv c m ret) tS m :=
  ⟨tEnv_wf S.layout S.sofar (S.ds_lv hp) D, tEnv_match D (D.slot S.layout S.sofar (S.ds_lv hp) (o := 320)
    (by decide) S.res)⟩
/-- **At a call leaf that wrote its return address only.** -/
theorem TSite.leaf (S : TSite c σ me lv tb F K) (hp : ds <+: F) {m : MachineData}
    (D : TRun c σ X me ds σ' m) {ret : BitVec 64} {lf : Leaf} {sp : LSpec} (his : LeafIs lf sp)
    (hm : Match (tEnv c m ret) lf.S m1) (hmem : sp.mem = retM) (hrsp : (.rsp, .ptr 0 0) ∈ sp.regs) :
    AtCall c σ X me lv ds tb σ' m1 ∧ Kept m.dmem m1.dmem ∧
      SameOutside m.dmem m1.dmem (InRange (c.R - 8#64) 8) :=
  have ⟨h1, h2, h3⟩ := leaf_call (S.start hp D ret).1 hm (his.2.2.1.trans hmem)
    (his.2.2.2 _ hrsp)
  ⟨D.call S.layout S.sofar S.env (S.ds_lv hp) h1 h2 (fun _ h ↦ .inl h) h3 hm.df, h1, h2⟩
/-- A byte kept is safe along the run, in no block freed. -/
theorem TSite.keep_safe (S : TSite c σ me lv tb F K) (hp : ds <+: F) {m : MachineData}
    (hl : ∀ x, x ∈ σ'.live ↔ x ∈ σ.live ∧ x ∉ ds) (hs : Sofar c σ' (left lv ds) tb m.dmem)
    {p : BitVec 64} (hK : K p) :
    Safe c σ' m.dmem p ∧ ∀ x ∈ F, x ∉ ds → ¬ InRange x.1 x.2 p := by
  rcases S.keep p hK with ⟨r, hr, hin⟩ | ⟨x, hx, hxF, hin⟩
  · refine ⟨hs.obj_safe S.layout hr hin, fun y hy hyd hin' ↦ ?_⟩
    have hly := (hl y).mpr ⟨S.sofar.live_of_lv (S.sub y hy), hyd⟩
    exact not_inRange_of_apart' (S.layout.objs_noWrap r hr) (hs.apart.2.2 y hly).2.1
      (hs.objsLive r hr y hly) hin hin'
  · have hlx := (hl x).mpr ⟨hx, fun h ↦ hxF (hp.subset h)⟩
    refine ⟨hs.live_safe hlx hin, fun y hy hyd hin' ↦ ?_⟩
    have hly := (hl y).mpr ⟨S.sofar.live_of_lv (S.sub y hy), hyd⟩
    exact not_inRange_of_apart' (hs.apart.2.2 x hlx).2.1 (hs.apart.2.2 y hly).2.1
      (apart_of_pairwise hs.apart.2.1 hlx hly fun e ↦ hxF (e ▸ hy)) hin hin'
/-- A safe byte is not the return address's slot's. -/
theorem safe_not_slot (hs : Sofar c σ lv tb me.dmem) {p : BitVec 64} (h : Safe c σ' m1.dmem p) :
    ¬ InRange (c.R - 8#64) 8 p := fun hp ↦
  h.2 (scratchRet_of_scratch (c.call_scratch (hs.ret_callStk hp)))
/-- **A test and its free**: from directive `i0`, `bs` (nothing, or the block `x` points at) given
back, on to `i`, or with nothing to free to `i1`. -/
theorem opt_free' (S : TSite c σ me lv tb F K) {st : MachineState} (D : TRun c σ X me ds σ' st.data)
    {i0 i : Nat} (hpc : st.pc = Host.addrOf (c.k + i0)) {T : List Nat} {sps : List LSpec}
    (hw : ∃ l, run code jumpTargets T i0 tS = some l ∧ meets l sps = true)
    {cnd : SBool} {z : Bool} {i1 : Nat} {x y : Sym} {r : Reg64} (hr : calleeSaved r = true)
    (hsp : ∀ sp ∈ sps, sp = atSp cnd z i1 r y ∨ sp = freeSp cnd (!z) i x r y)
    (hc : callsTo i sps = true) {bs : List Region} (hp : ds ++ bs <+: F)
    (hcase : (cnd.eval (envAt c st.data i) = z ∧ bs = []) ∨
      (cnd.eval (envAt c st.data i) = !z ∧ ∃ b, bs = [b] ∧ x.eval (envAt c st.data i) = b.1))
    {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, (bs = [] → st2.pc = Host.addrOf (c.k + i1)) →
      (bs ≠ [] → st2.pc = Host.addrOf (c.k + i)) →
      TRun c σ X me (ds ++ bs) σ2 st2.data →
      reg st2.data r = y.eval (envAt c st.data i) →
      (∀ p, K p → st2.data.dmem.get? p = st.data.dmem.get? p) →
      Eventually (step1 Host.exe) Q st2) : Eventually (step1 Host.exe) Q st := by
  have hp0 : ds <+: F := (List.prefix_append _ _).trans hp
  obtain ⟨hwf, hm⟩ := S.start hp0 D (Host.addrOf (c.k + i)).toBitVec
  refine walk_meets S.placed hw hwf rfl hc hpc hm fun sp hs lf st1 his hl ↦ ?_
  obtain ⟨hm1, hcd, hst⟩ := hl
  rcases hsp sp hs with rfl | rfl
  · have h1 : cnd.eval (envAt c st.data i) = z := cond1 his hcd rfl
    rcases hcase with ⟨-, rfl⟩ | ⟨h2, -⟩
    · refine cont st1 σ' (fun _ ↦ leaf_pc his rfl hst) (fun h ↦ absurd rfl h)
        ?_ (his.reg hm1 (v := y) (by simp [atSp])) fun p _ ↦ by
        rw [hm1.dmem_eq_ro hwf his.2.2.1]
        rfl
      rw [List.append_nil]
      exact D.at_leaf hwf his hm1 rfl (by simp [atSp])
    · rw [h1] at h2
      exact absurd h2 (by cases z <;> decide)
  · have h1 : cnd.eval (envAt c st.data i) = !z := cond1 his hcd rfl
    rcases hcase with ⟨h2, -⟩ | ⟨-, b, rfl, hx⟩
    · rw [h1] at h2
      exact absurd h2 (by cases z <;> decide)
    have hbF : b ∈ F := hp.subset (List.mem_append_right _ (List.mem_singleton_self _))
    have hbd : b ∉ ds := not_mem_of_prefix S.nodup hp (List.mem_singleton_self _)
    obtain ⟨A, -, hso⟩ := S.leaf hp0 D his hm1 rfl (by simp [freeSp])
    have hst' : Stop.Ok (envAt c st.data i) c.k st1 (.callAt (.load 1 0 8) i) := by
      have := hst
      rw [his.2.1] at this
      exact this
    obtain ⟨hpcf, hret⟩ := callAt_ok hst' (tgot D (l := "free") (by decide) (r := 1) rfl)
    refine t_free S.layout S.free S.sofar D A hpcf ((his.reg hm1 (v := x) (by simp [freeSp])).trans hx)
      (S.sub b hbF) hbd fun st2 σ2 hpc2 D2 hsv hk ↦ cont st2 σ2 (fun h ↦ by cases h)
        (fun _ ↦ hpc2.trans hret) D2 ?_ fun p hK ↦ ?_
    · exact (hsv r hr).trans (his.reg hm1 (v := y) (by simp [freeSp]))
    · obtain ⟨hs1, hs2⟩ := S.keep_safe hp0 D.mem_live A.sofar hK
      exact (hk p hs1 (hs2 b hbF hbd)).trans (hso p (safe_not_slot S.sofar hs1))
/-- **A test and its free**, one directive next. -/
theorem opt_free (S : TSite c σ me lv tb F K) {st : MachineState} (D : TRun c σ X me ds σ' st.data)
    {i0 i : Nat} (hpc : st.pc = Host.addrOf (c.k + i0)) {T : List Nat} {sps : List LSpec}
    (hw : ∃ l, run code jumpTargets T i0 tS = some l ∧ meets l sps = true)
    {cnd : SBool} {z : Bool} {i1 : Nat} {x y : Sym} {r : Reg64} (hr : calleeSaved r = true)
    (hsp : ∀ sp ∈ sps, sp = atSp cnd z i1 r y ∨ sp = freeSp cnd (!z) i x r y)
    (hc : callsTo i sps = true) {bs : List Region} (hp : ds ++ bs <+: F)
    (hcase : (cnd.eval (envAt c st.data i) = z ∧ bs = [] ∧ i1 = i) ∨
      (cnd.eval (envAt c st.data i) = !z ∧ ∃ b, bs = [b] ∧ x.eval (envAt c st.data i) = b.1))
    {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, st2.pc = Host.addrOf (c.k + i) → TRun c σ X me (ds ++ bs) σ2 st2.data →
      reg st2.data r = y.eval (envAt c st.data i) →
      (∀ p, K p → st2.data.dmem.get? p = st.data.dmem.get? p) →
      Eventually (step1 Host.exe) Q st2) : Eventually (step1 Host.exe) Q st :=
  opt_free' S D hpc hw hr hsp hc hp (hcase.imp (fun h ↦ ⟨h.1, h.2.1⟩) id) fun st2 σ2 h1 h2 ↦
    cont st2 σ2 (by
      rcases hcase with ⟨-, e, e1⟩ | ⟨-, b, e, -⟩
      · rw [h1 e, e1]
      · exact h2 (by rw [e]; exact List.cons_ne_nil _ _))
/-- A capacity's test. -/
theorem cap_test {m : MachineData} {o i : Nat} {v : VecHdr}
    (h : WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 v.cap.toNat) :
    (cZ (.load 0 (o + 8) 8)).eval (envAt c m i) = decide (v.cap = 0) := by
  have e : (Sym.load 0 (o + 8) 8).eval (envAt c m i) = v.cap := by
    have h := tload (ret := (Host.addrOf (c.k + i)).toBitVec) h
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact h
  rw [cZ_eval, e]
/-- A pointer, loaded. -/
theorem ptr_load {m : MachineData} {o i : Nat} {q : BitVec 64}
    (h : WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 q.toNat) :
    (Sym.load 0 (o + 8) 8).eval (envAt c m i) = q := by
  have h := tload (ret := (Host.addrOf (c.k + i)).toBitVec) h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h
/-- A `Vec`'s words along the run. -/
theorem TSite.vec (S : TSite c σ me lv tb F K) (hp : ds <+: F) {m : MachineData}
    (D : TRun c σ X me ds σ' m) {o n : Nat} {v : VecHdr} (ho : SlotOk o 24)
    (hv : VecHdrAt me.dmem (c.R + BitVec.ofNat 64 o) v n) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 v.cap.toNat ∧
      WordAt m.dmem (c.R + BitVec.ofNat 64 (o + 8)) 8 v.ptr.toNat := by
  obtain ⟨h1, h2, -⟩ := D.vec S.layout S.sofar (S.ds_lv hp) ho hv
  refine ⟨h1, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact h2
omit [Host] in
/-- A `Vec`'s block, by its capacity. -/
theorem vec_case (v : VecHdr) (size : Nat) : (v.cap = 0 ∧ v.block size = []) ∨
    (v.cap ≠ 0 ∧ v.block size = [(v.ptr, size * v.cap.toNat)]) := by
  by_cases h : v.cap = 0
  · exact .inl ⟨h, by simp [VecHdr.block, h]⟩
  · exact .inr ⟨h, by simp only [VecHdr.block, h, ite_false]⟩
/-- **A `Vec` freed**, its header in the frame at `o`, RBX kept. -/
theorem vec_free (S : TSite c σ me lv tb F K) {st : MachineState} (D : TRun c σ X me ds σ' st.data)
    {i0 i o n size : Nat} (hpc : st.pc = Host.addrOf (c.k + i0)) {T : List Nat}
    (hw : ∃ l, run code jumpTargets T i0 tS = some l ∧ meets l (vecSp o i) = true)
    {v : VecHdr} (ho : SlotOk o 24) (hv : VecHdrAt me.dmem (c.R + BitVec.ofNat 64 o) v n)
    (hp : ds ++ v.block size <+: F) {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, st2.pc = Host.addrOf (c.k + i) →
      TRun c σ X me (ds ++ v.block size) σ2 st2.data → reg st2.data .rbx = reg st.data .rbx →
      (∀ p, K p → st2.data.dmem.get? p = st.data.dmem.get? p) →
      Eventually (step1 Host.exe) Q st2) : Eventually (step1 Host.exe) Q st := by
  obtain ⟨h1, h2⟩ := S.vec ((List.prefix_append _ _).trans hp) D ho hv
  refine opt_free S D hpc hw (cnd := cZ (.load 0 (o + 8) 8)) (z := true) (i1 := i)
    (x := .load 0 (o + 8 + 8) 8) (y := .reg .rbx) (r := .rbx) rfl (fun sp hs ↦ ?_)
    (by simp [callsTo, vecSp, atSp, freeSp]) hp ?_ cont
  · simpa only [vecSp, List.mem_cons, List.not_mem_nil, or_false, Bool.not_true] using hs
  · rw [cap_test h1, ptr_load h2]
    rcases vec_case v size with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl ⟨decide_eq_true e1, e2, rfl⟩
    · exact .inr ⟨decide_eq_false e1, _, e2, rfl⟩
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
