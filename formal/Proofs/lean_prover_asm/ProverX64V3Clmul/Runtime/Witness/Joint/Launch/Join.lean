import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Held
import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Out
import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrameTarget
import ProverX64V3Clmul.Runtime.Witness.Joint.AfterJoin
import ProverX64V3Clmul.Execute.SegRun.Top.HostCtx
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Witness.ModelLibrary
import ProverAsm.Witness.Place.Lists
import ProverAsm.Heavy

/-!
# P.07: a state at the workers' join

The pass of `Pass.lean` where the two segments ended: each output holds its segment's result and owns four blocks.

- `ran_segs`: the outputs' facts; `joined`: the machine at 2131 (`AtRan`);
- **`finishFrame_met`**: this state meets each premise of `Deployment.P07.Target.finishFrame`, on a host with two threads.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segmentCount segMachine SegOut RunSegs mergeAll LinksBy Prediction Arg)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells)
open Cells1216 (wf)

/-! ## The outputs' blocks -/

def stO (j : Nat) : BitVec 64 := if j = 0 then 0x12060810#64 else 0x120C08B0#64
def cnO (j : Nat) : BitVec 64 := if j = 0 then 0x12060850#64 else 0x120C08F0#64
def roO (j : Nat) : BitVec 64 := if j = 0 then 0x12060870#64 else 0x120C0910#64
def ckO (j : Nat) : BitVec 64 := if j = 0 then 0x120608A0#64 else 0x120C0940#64

/-- The output's blocks. -/
def oblO (j : Nat) : List Region := outBl (stO j) (cnO j) (roO j) (ckO j)

def outSizes : List Nat := [40, 4, 24, 393216, 40, 4, 24, 393216]

theorem blocks_out : blocksAt 0x12060800 outSizes = oblO 0 ++ oblO 1 ∧ nexts 0x12060800 outSizes = 0x12120940 := ⟨rfl, rfl⟩

/-- Their bytes, for the segment from `a`. -/
noncomputable def outP1 (j a : Nat) : List Put :=
  [(stO j, 40, wf (stW (pl + 288#64) (a + 8))), (cnO j, 4, wf fun _ ↦ BitVec.ofNat 64 8), (roO j, 24, wf (ckW (ckO j) 8)), (ckO j, 393216, wf (rowW a))]

/-- The outputs' bytes; `gr`: the static empty group. -/
noncomputable def outF (gr : BitVec 64) (i : Nat) : UInt8 :=
  if i < 584 then wf (oW gr (stO 0) (cnO 0) (roO 0) 5) i else wf (oW gr (stO 1) (cnO 1) (roO 1) 13) (i - 584)

section
variable [Host] {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw u : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {σ0 σ : RtState} {xb : List Region} {d0 d : DataMem}

local notation "ec" => call2 c σ0 d0

/-- **The state of the pass where the segments have ended**, the run in the objects at the iteration `u`. -/
abbrev EndOf (u : Nat) (e : SegRun.Top.Ctx) (σ : RtState) (d : DataMem) : Prop :=
  PassOf e (oblO 0 ++ oblO 1) (outP1 0 5 ++ outP1 1 13) 21 u (outF (addrOf SegRun.Args.emptyGroupLabel)) σ d

/-- **The state of the pass at the join.** -/
abbrev JoinOf (e : SegRun.Top.Ctx) (σ : RtState) (d : DataMem) : Prop := EndOf 5 e σ d

/-- There is one. -/
theorem join_of (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (S : Warm ec P l (InRange pl 2128) σ0 objB d0) (u : Nat) : ∃ σ d, EndOf u ec σ d ∧ Warm ec P l (InRange pl 2128) σ (blV ++ (ownV ++ (oblO 0 ++ oblO 1))) d := by
  obtain ⟨σ, d, h, hw, -, -⟩ := pass_of R E (warm_carried (E.lib R).2.layout) S false nofun 21 u (outF (addrOf SegRun.Args.emptyGroupLabel)) outSizes (outP1 0 5 ++ outP1 1 13) (by decide) (by rw [blocks_out.2]; decide) rfl
  rw [blocks_out.1] at h hw
  exact ⟨σ, d, h, hw⟩

/-- **Each output and its blocks have their bytes.** -/
theorem outHas (H : EndOf u ec σ d) {j : Nat} (hj : j < 2) :
    OutHas d (addrOf SegRun.Args.emptyGroupLabel) (pl + 288#64) (SegRun.slot obA j) (stO j) (cnO j) (roO j) (ckO j) (5 + 8 * j) := by
  have hf : Has d (obA, 1168, outF (addrOf SegRun.Args.emptyGroupLabel)) := H.bytes _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (by simp [ownP]))))
  have hx : ∀ x ∈ outP1 0 5 ++ outP1 1 13, Has d x := fun x hx ↦ H.bytes x (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hx)))
  have hout : Has d (SegRun.slot obA j, 584, wf (oW (addrOf SegRun.Args.emptyGroupLabel) (stO j) (cnO j) (roO j) (5 + 8 * j))) := fun i hi ↦ by
    have hi : i < 584 := hi
    have h := hf (584 * j + i) (by show 584 * j + i < 1168; omega)
    have e : SegRun.slot obA j + BitVec.ofNat 64 i = obA + BitVec.ofNat 64 (584 * j + i) := by
      show obA + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 i = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    show d.get? (SegRun.slot obA j + BitVec.ofNat 64 i) = _
    rw [e]
    refine h.trans (congrArg some ?_)
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · show outF _ (584 * 0 + i) = _
      rw [Nat.mul_zero, Nat.zero_add]
      exact ite_eq_left hi
    · show outF _ (584 * 1 + i) = _
      unfold outF
      rw [ite_eq_right (by omega), Nat.mul_one, Nat.add_sub_cancel_left]
  have sub : ∀ x ∈ outP1 j (5 + 8 * j), Has d x := fun x h ↦ hx x (by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h)
  exact ⟨hout, sub _ (by simp [outP1]), sub _ (by simp [outP1]), sub _ (by simp [outP1]), sub _ (by simp [outP1])⟩

omit [Host] in
theorem obl_pos {j : Nat} : ∀ b ∈ oblO j, 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 := fun b hb ↦ by
  have key : ∀ j, j = 0 ∨ j ≠ 0 := fun j ↦ by omega
  simp only [oblO, outBl, List.mem_cons, List.not_mem_nil, or_false] at hb
  unfold stO cnO roO ckO at hb
  rcases hb with rfl | rfl | rfl | rfl <;> split <;> exact ⟨by decide, by decide⟩

/-- The cells in the pages. -/
theorem cells_held (H : EndOf u ec σ d) : ∀ i < 131072, CellAt d (cellAddr pgA i) (cellsK 21 i) :=
  cells_of (pt := ptA) (fun x hx ↦ H.bytes x (List.mem_append_left _ (List.mem_append_left _ (by simp only [blP, List.mem_append]; exact .inl (.inl (.inl (.inl hx)))))))
    (fun i ↦ by unfold cellsK; split <;> (try split) <;> first | decide | (dsimp only; decide))

/-- **The segments' results.** -/
theorem ran_segs (R : Real c tls off Sw) (H : EndOf u ec σ d) : RanSegs ec (St 5) pred 22 obA pgA oblO (ownV ++ (oblO 0 ++ oblO 1)) d := by
  have hsg : segmentCount 22 (SegRun.Top.Ctx.threads ec) = 2 := ec_seg R
  have hbs : Pass.bs 22 (SegRun.Top.Ctx.threads ec) = [5, 13, 21] := ec_bs R
  obtain ⟨g1, g2⟩ := H.env.2.consts _ List.mem_cons_self
  unfold RanSegs
  rw [hsg, hbs]
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (by simp [vecB, SegRun.outBytes])), fun j hj b hb ↦ List.mem_append_right _ ?_, by decide, fun j _ b hb ↦ (obl_pos b hb).2, fun j hj ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ hb
  have hO := outHas H hj
  have hen : (pl + 288#64 : BitVec 64) ≠ 0 := by decide
  have hst : pred.stop ([5, 13, 21].getD (j + 1) 0) = .at 0 0 (5 + 8 * j + 8) := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  have hown : ∀ k, pred.Owns ([5, 13, 21].getD j 0) ([5, 13, 21].getD (j + 1) 0) k → F 5 + 16 * j ≤ k ∧ k < F 5 + 16 * j + 16 := fun k hk ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have e1 := pred_start (k := 5) (by decide) (by decide)
      have e2 := pred_start (k := 13) (by decide) (by decide)
      unfold Prediction.Owns at hk
      simp only [List.getD_cons_zero, List.getD_cons_succ, e1, e2] at hk
      unfold F ProverAsm.Model.Segments.low at *
      omega
    · have e1 := pred_start (k := 13) (by decide) (by decide)
      have e2 := pred_start (k := 21) (by decide) (by decide)
      unfold Prediction.Owns at hk
      simp only [List.getD_cons_zero, List.getD_cons_succ, e1, e2] at hk
      unfold F ProverAsm.Model.Segments.low at *
      omega
  obtain ⟨y, hw, hc, hrows⟩ := seg_walk_from hj
  have hso : ProverAsm.Model.Segments.segOut (segMachine (SegRun.Top.Ctx.plan ec)) (.ok (true, (y, outK (5 + 8 * j)))) = some (y, outK (5 + 8 * j)) := rfl
  have hOA := outAt_of hO (by omega) hen g2.1
  have hcell : ∀ k, pred.Owns ([5, 13, 21].getD j 0) ([5, 13, 21].getD (j + 1) 0) k → CellAt d (cellAddr pgA k) (y.1.cells k) := fun k hk ↦ by
    have h := hown k hk
    rw [hc k h.1 h.2]
    exact cells_held H k (by unfold F at h; omega)
  have hal : roO j ≠ 0 ∧ (roO j).toNat % 8 = 0 ∧ (ckO j).toNat % 8 = 0 := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  constructor
  · unfold SegRun.SegRan
    rw [hst]
    refine ⟨.ok (true, (y, outK (5 + 8 * j))), hw, ?_, fun x g hx k hk ↦ ?_, fun g hg ↦ ⟨?_, 1, has_word0 hO.out (by decide) rfl, by decide⟩, fun h ↦ ?_, fun b hb ↦ (obl_pos b hb).1, fun k hk ↦ ⟨_, hcell k hk⟩, fun g hg prog hp ↦ ?_⟩
    · rw [hso]
      exact ⟨_, hOA⟩
    · rw [hso] at hx
      cases hx
      exact hcell k hk
    · rw [hso] at hg
      cases hg
      exact heap_of hO (by omega) hen g2.1 g2.2 fun p hp ↦ ⟨_, ProverX64V3Clmul.Execute.SegWalk.Kit.group_mem_walkConsts, hp⟩
    · rw [hso] at h
      cases h
    · obtain ⟨rs, rh, h1, h2⟩ := outRows_of hO (by omega) ⟨hal.1, hal.2.1⟩ hal.2.2 prog hp
      refine ⟨rs, rh, ?_, h2⟩
      rw [hst]
      exact hrows prog rs h1
  · unfold SegRun.SegRanFix
    rw [hst]
    refine ⟨.ok (true, (y, outK (5 + 8 * j))), hw, fun g hg ↦ ?_⟩
    rw [hso] at hg
    cases hg
    exact fix_of hO

/-! ## The cut -/

/-- The machine at the directive `i`, with the outputs' bytes in RBX. -/
def machine (e : SegRun.Top.Ctx) (i : Nat) (d : DataMem) : MachineState :=
  ⟨{ e.m0 with regs := { e.m0.regs with rsp := ⟨e.R⟩, rbx := ⟨1168#64⟩ }, dmem := d }, Host.addrOf (e.k + i)⟩

/-- **The base of a cut**. -/
theorem base_of {ex : List Region} {exP : List Put} {k : Nat} {f : Nat → UInt8} (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : PassOf ec ex exP k u f σ d) (i : Nat) :
    Base ec i σ (blV ++ (ownV ++ ex)) (ec).tb0 (machine ec i d) := ⟨⟨rfl, rfl⟩, (E.lib R).1.df, saved_of H, H.so⟩

/-- **The state at the workers' join**, 2131. -/
theorem joined (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : JoinOf ec σ d) (S : Warm ec P l (InRange pl 2128) σ (blV ++ (ownV ++ (oblO 0 ++ oblO 1))) d) :
    Merge.AtRan ec (St 0) (St 0) (St 5) pred 22 (ems 5) blV (ownV ++ (oblO 0 ++ oblO 1)) σ (ec).tb0 (machine ec 2131 d) := by
  have hsg : segmentCount 22 (SegRun.Top.Ctx.threads ec) = 2 := ec_seg R
  have hT : SegRun.Top.Ctx.threads ec = 2 := R.threads
  have L := (E.lib R).2
  have RS := ran_segs R H
  have nd := (List.nodup_append.1 H.nodup).2.1
  have nd1 := List.nodup_append.1 nd
  have hr : Has d ((ec).ra, 288, wf (raW stA cnA roA 1 1 5 5 5)) := H.bytes _ (List.mem_append_right _ (by simp [objP]))
  have inEx : ∀ j < 2, ∀ x ∈ oblO j, x ∈ oblO 0 ++ oblO 1 := fun j hj x hx ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  have hob : outBlock ec 22 obA = (obA, 1168) := by
    show (obA, SegRun.outBytes * segmentCount 22 (SegRun.Top.Ctx.threads ec)) = _
    rw [hsg]
    rfl
  have hlive : ∀ b ∈ ownV ++ (oblO 0 ++ oblO 1), b ∈ σ.live := fun b hb ↦ H.so.live_of_lv (List.mem_append_right _ hb)
  have houts : (fun b ↦ b ∈ oblO 0 ++ oblO 1) = fun b ↦ ∃ j < segmentCount 22 (SegRun.Top.Ctx.threads ec), b ∈ oblO j := by
    funext b
    rw [hsg]
    refine propext ⟨fun h ↦ (List.mem_append.1 h).elim (fun h ↦ ⟨0, by decide, h⟩) fun h ↦ ⟨1, by decide, h⟩, fun ⟨j, hj, h⟩ ↦ inEx j hj b h⟩
  have hheld := own_of H hr
  rw [houts] at hheld
  exact {
    ran := {
      base := base_of R E H 2131
      pass := ⟨St 5, pass5 rfl rfl hT, prepared.symm⟩
      passE := passE5 rfl rfl rfl hT rfl
      site := ⟨P, l, (site_of H S).1⟩
      slots := ⟨_, slots_of H⟩
      ran := ⟨obA, pgA, oblO, RS⟩
      ownLive := fun b hb ↦ ⟨hlive b hb, (H.so.apart.2.2 b (hlive b hb)).2.2.2.2.1⟩ }
    rbx := by
      rw [hsg]
      rfl
    outs := ⟨obA, pgA, oblO, RS, {
      keep := keep_of R E H
      objs := fun g hC hf ↦ objs_held R E H hC hf (by decide)
      rest := fun k hk hno ↦ by
        have hk : k < 131072 := hk
        have e : (St 5).1.cells k = cellsK 21 k := by
          show cellsK 5 k = cellsK 21 k
          by_cases h1 : k < F 5
          · exact (cells_below (by decide) h1).symm
          · by_cases h2 : F 21 ≤ k
            · rw [cellsK_at h2, cellsK_at (by omega)]
            · refine absurd ?_ (hno (if k < F 13 then 0 else 1) (by rw [hsg]; split <;> decide))
              rw [ec_bs R]
              have e1 := pred_start (k := 5) (by decide) (by decide)
              have e2 := pred_start (k := 13) (by decide) (by decide)
              have e3 := pred_start (k := 21) (by decide) (by decide)
              split
              · unfold Prediction.Owns
                simp only [List.getD_cons_zero, List.getD_cons_succ, e1, e2, Nat.zero_add]
                unfold F ProverAsm.Model.Segments.low at *
                omega
              · unfold Prediction.Owns
                simp only [List.getD_cons_zero, List.getD_cons_succ, e2, e3, Nat.reduceAdd]
                unfold F ProverAsm.Model.Segments.low at *
                omega
        rw [e]
        exact cells_held H k hk
      past := fun k hk ↦ cellsK_at (Nat.le_trans (by decide) hk)
      fresh := fun j hj x hx e ↦ by
        rw [hsg] at hj
        exact nd1.2.2 (obA, 1168) (by simp [ownV, vecB]) x (inEx j hj x hx) (hob ▸ e.symm)
      apart := by
        rw [hsg]
        have e : SegRun.outsBlocks oblO 2 = oblO 0 ++ oblO 1 := rfl
        rw [e]
        exact live_disjoint H.so.apart nd1.2.1 fun b hb ↦ hlive b (List.mem_append_right _ hb)
      kitOff := fun j hj q hq ⟨b, hb, hin⟩ ↦ by
        rw [hsg] at hj
        exact (H.so.ro_quiet (L.kit q hq)).2.2.2 (.inr ⟨b, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (inEx j hj b hb))), hin⟩)
      tableOff := ⟨gH, table_of H, fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb), fun j hj x hx h ↦ by
        rw [hsg] at hj
        exact nd1.2.2 x (List.mem_append_right _ h) x (inEx j hj x hx) rfl⟩
      held := ⟨hdV, [], hheld, rfl, hsg.symm⟩ }, 1, has_word hr 40 1 rfl (by decide) rfl, fun i hi _ ↦ by
        rw [hsg] at hi
        exact has_word (outHas H hi).out 40 1 rfl (by decide) rfl⟩
    counts := by
      refine ⟨fun k ↦ ?_, Nat.zero_le _⟩
      show (cellsK 0 k).count ≤ _
      have e : cellsK 0 k = .unwritten := by unfold cellsK F; exact ite_eq_right (by omega)
      rw [e]
      exact Nat.zero_le _ }

end

host_same_at ExecuteMem.code ExecOnce.SegRunPre Merge.AtRan SiteIn AtSite

open ProverAsm.Witness.ColdLib (host2 hostM) in
/-- The host whose library answers has the same labels and addresses as `host2`, and the walk's code at the same places. -/
theorem same_hostM {rt : Runtime} {tb : BitVec 64} {gives : MachineState → MachineState → Prop} : HostSameAt ExecuteMem.code (hostM rt tb gives) host2 where
  labels := ProverAsm.Witness.ColdLib.labelsM
  addr := funext ProverAsm.Witness.ColdLib.addrM
  tp := rfl
  refuses := rfl
  code := funext fun _ ↦ propext ⟨placed_unmask (H := host2) (by heavy_decide), ProverAsm.Witness.ColdLib.placedM_at (f := ProverAsm.Witness.Place.Execute2.fExecuteMem) (ProverAsm.Witness.Place.Lists.in_Execute2 (by simp [ProverAsm.Witness.Place.Execute2.fns]))⟩

/-- **The premises of P.07's `finishFrame` hold together** on the host `H`, with two threads and a dispatch of two segments. -/
def FinishMet [H : Host] : Prop := ∃ (libcStack : Nat) (tls : BitVec 64) (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState) (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (z : StackParts),
    (c.threads = 2 ∧ gs.length = 2) ∧
    DispKit.LibraryAnswers c.rt libcStack tls ∧ @PltJmp (DispKit.cutHost H (c.k + 3625)) "__tls_get_addr" ∧ libcStack ≤ c.S ∧ PinnedCalleePlacement ProverAsm.Statement.X64.proverFunctions mergeCode ∧
    NativeRustcX64.Placed SegmentsRun.code c.k ∧ st.data.fsBase = Host.tp ∧ (∀ q, c.KSreads q → c.K.reads q) ∧
    (∃ entry : SegRun.Top.Ctx, NoWrap entry.pl 48 ∧
      ExecOnce.SegRunPre entry.K entry.E entry.rt entry.S entry.σ0 entry.plan entry.prog entry.threads entry.x0 entry.es0 entry.bl0 entry.tb0 entry.m0 ∧
      (c = entry ∨ ∃ σ0 σ1 pn launch warm, ColdSetupAt entry σ0 σ1 pn launch warm ∧ c = entry.rebase σ1 pn)) ∧
    Merge.AtRan c s t yp p n es bl own σ tb st ∧ SiteIn c σ tb (bl ++ own) st.data.dmem ∧ WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat ∧ LinksBy s ∧
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w ∧
    ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + WalkMem.walkFrame) P.Sd

/-- **They do at a host `K` with the labels and addresses of `H` and the walk's code at the same places**, if its library answers, where `H` has a call of `segments::run` with the pool set up. -/
theorem finish_met_at [H : Host] {c : SegRun.Top.Ctx} {rt : Runtime} {tls : BitVec 64} {off Sw : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} (R : Real c tls off Sw) (hrt : c.rt = rt) (hB : c.rt.budget = 1312)
    (S0 : Warm c P l (fun _ ↦ False) c.σ0 c.bl0 c.m0.dmem) {K : Host} (Q : HostSameAt ExecuteMem.code K H) (hans : @DispKit.LibraryAnswers K rt rt.budget tls) (hplt : ∀ n, @PltJmp (DispKit.cutHost K n) "__tls_get_addr")
    (hlist : @ProverAsm.Contract.Prove.PlacedCode.ListPlaced K) (hseg : ∀ k, @NativeRustcX64.Placed H SegmentsRun.code k → @NativeRustcX64.Placed K SegmentsRun.code k) : @FinishMet K := by
  let _ : Host := H
  subst hrt
  obtain ⟨σ0, xb, d0, E, S1, -⟩ := entry_of R (warm_carried R.layout) S0
  obtain ⟨σ, d, H, S⟩ := join_of R E (E.warm S1) 5
  obtain ⟨hS, L⟩ := E.lib R
  have hb : Pass.bs 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0)) = ProverAsm.Model.Segments.bounds 22 (segmentCount 22 2) := (ec_bs R).trans bounds_eq.symm
  have hst : (call2 c σ0 d0).S = 8000 := R.stack.trans (by rw [hB])
  have hsd : ∀ P' l', @AtSite K ((call2 c σ0 d0).to Q.toHostSame) P' σ l' (call2 c σ0 d0).tb0 (blV ++ (ownV ++ (oblO 0 ++ oblO 1))) d → P'.Sd + drainFrame + 232 ≤ 8000 + walkFrame := fun P' l' h ↦ by
    rw [AtSite.hostSame _ _ Q.toHostSame] at h
    exact hst ▸ h.ctx.stack.sd
  have hpre : @ExecOnce.SegRunPre K (call2 c σ0 d0).K ((call2 c σ0 d0).E.to Q.toHostSame) (call2 c σ0 d0).rt (call2 c σ0 d0).S (call2 c σ0 d0).σ0 (call2 c σ0 d0).plan (call2 c σ0 d0).prog (call2 c σ0 d0).threads (call2 c σ0 d0).x0
      (call2 c σ0 d0).es0 (call2 c σ0 d0).bl0 (call2 c σ0 d0).tb0 (call2 c σ0 d0).m0 := by
    rw [ExecOnce.SegRunPre.hostSame _ _ Q]
    exact hS.toSegRunPre
  have hran : @Merge.AtRan K ((call2 c σ0 d0).to Q.toHostSame) (St 0) (St 0) (St 5) pred 22 (ems 5) blV (ownV ++ (oblO 0 ++ oblO 1)) σ (call2 c σ0 d0).tb0 (machine (call2 c σ0 d0) 2131 d) := by
    rw [Merge.AtRan.hostSame _ _ Q]
    exact joined R E H S
  have hsite : @SiteIn K ((call2 c σ0 d0).to Q.toHostSame) σ (call2 c σ0 d0).tb0 (blV ++ (ownV ++ (oblO 0 ++ oblO 1))) d := by
    rw [SiteIn.hostSame _ _ Q.toHostSame]
    exact ⟨P, l, (site_of H S).1, fun _ ↦ (site_of H S).2⟩
  have hsz : c.rt.budget ≤ (call2 c σ0 d0).S := by rw [hst, hB]; decide
  exact ⟨c.rt.budget, tls, (call2 c σ0 d0).to Q.toHostSame, St 0, St 0, St 5, pred, 22, ems 5, blV, ownV ++ (oblO 0 ++ oblO 1), σ, _, machine (call2 c σ0 d0) 2131 d, obA, _, [outK 5, outK 13], _,
    ⟨8000 + walkFrame, 8000 + walkFrame, 8000 + walkFrame, 8000 + walkFrame - 232, 0⟩, ⟨R.threads, rfl⟩, hans, hplt _, hsz, ⟨mergeCode_sub, hlist⟩, hseg _ R.lib.code, R.base.trans (congrArg id Q.tp).symm, fun _ h ↦ h,
    ⟨(call2 c σ0 d0).to Q.toHostSame, by show NoWrap pl 48; unfold NoWrap; decide, hpre, .inl rfl⟩, hran, hsite, fr H 536 _ rfl (by decide) rfl, fun k ↦ Nat.zero_le _,
    hb ▸ segs_run, hb ▸ segs_merge, fun P' l' h ↦ by
      have h1 := hsd P' l' h
      show StackParts.Fit _ ((call2 c σ0 d0).S + walkFrame) _
      rw [hst]
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by dsimp only; omega, Nat.zero_le _, by dsimp only; omega⟩⟩

open ProverAsm.Witness.ColdLib (host2 hostM) in
/-- **P.07: all premises of `finishFrame` hold together**, on a host whose C library is no code but answers as its contracts say. -/
theorem finishFrame_met : ∃ H : Host, @FinishMet H := by
  let _ : Host := host2
  obtain ⟨c, tls, off, Sw, P, l, R, hB, S0⟩ := real_at
  exact ⟨hostM c.rt tls fun _ _ ↦ True, finish_met_at R rfl hB S0 same_hostM (ProverAsm.Witness.ColdLib.answersM _)
    (fun _ ↦ @Meets.plt (DispKit.cutHost (hostM c.rt tls fun _ _ ↦ True) _) _ _ _ (@Meets.mask (hostM c.rt tls fun _ _ ↦ True) _ _ _ ProverAsm.Witness.ColdLib.meetsM _)) ProverAsm.Witness.ColdLib.listM
    fun _ ↦ ProverAsm.Witness.ColdLib.placedM_at (f := ProverAsm.Witness.Place.Execute4.fSegmentsRun) (ProverAsm.Witness.Place.Lists.in_Execute4 (by simp [ProverAsm.Witness.Place.Execute4.fns]))⟩

/-- **So the clause speaks of a run with two threads**: from this state it comes to `finish`, or to a refused allocation, and not to the address of `finish` before. -/
theorem finishFrame_two : ∃ (_ : Host) (c : SegRun.Top.Ctx) (st : MachineState), c.threads = 2 ∧ c.At 2131 st ∧ DispKit.FirstAt (· = Host.addrOf (c.k + 3625)) (fun fin ↦ ProverX64V3Clmul.Runtime.AllocAbort fin ∨ c.At 3625 fin) st := by
  obtain ⟨_, lS, tls, c, s, t, yp, p, n, es, bl, own, σ, tb, st, ob, s', gs, w, z, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := finishFrame_met
  exact ⟨_, c, st, h0.1, h9.ran.base.at', (Deployment.P07.Target.finishFrame_holds _ lS tls c s t yp p n es bl own σ tb st ob s' gs w z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15).mono
    fun _ h ↦ h.imp_right fun ⟨_, _, _, _, _, _, _, _, _, h⟩ ↦ h.1⟩

#guard_axioms finishFrame_met
#guard_axioms finishFrame_two

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
