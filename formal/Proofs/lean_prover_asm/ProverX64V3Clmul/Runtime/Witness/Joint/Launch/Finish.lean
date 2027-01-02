import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Join
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadNext
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountsOff
import ProverX64V3Clmul.Shim.P08.AppendTarget
import ProverX64V3Clmul.Runtime.Witness.Joint.AfterJoin
import ProverAsm.Heavy

/-!
# P.08: a state at `finish`, 3625

The pass of `Pass.lean` where the two segments are merged: the run in the objects is at the iteration 21, and the outputs are as the segments left them, since these have no link and no overlay.

- `outs_held`: the outputs' blocks by name; `finished`: the machine at 3625 (`AtFin`);
- **`p08_met`**: this state meets each premise of `Deployment.P08.Target.p08AppendCountFixup`, on a host with two threads.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segmentCount segMachine SegOut RunSegs mergeAll LinksBy Prediction Arg)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells mergedSeg)
open ProverAsm.Statement.RawVec ProverX64V3Clmul.Pool.FinishCall
open Cells1216 (wf)

section
variable [Host] {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw u : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {σ0 σ : RtState} {xb : List Region} {d0 d : DataMem}

local notation "ec" => call2 c σ0 d0

omit [Host] in
/-- No block of an output is off its list. -/
theorem obl_in {j : Nat} (hj : j < 2) : ∀ x ∈ oblO j, x ∈ oblO 0 ++ oblO 1 := fun x hx ↦ by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ hx

/-- **The outputs with their walks' rows, by name.** -/
theorem outs_held (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : EndOf 21 ec σ d) : OutsRan ec (St 5) pred 22 (ownV ++ (oblO 0 ++ oblO 1)) obA oblO 2 d := by
  have L := (E.lib R).2
  have nd := (List.nodup_append.1 H.nodup).2.1
  have nd1 := List.nodup_append.1 nd
  have hr : Has d ((ec).ra, 288, wf (raW stA cnA roA 1 1 5 21 21)) := H.bytes _ (List.mem_append_right _ (by simp [objP]))
  have hlive : ∀ b ∈ ownV ++ (oblO 0 ++ oblO 1), b ∈ σ.live := fun b hb ↦ H.so.live_of_lv (List.mem_append_right _ hb)
  have houts : (fun b ↦ b ∈ oblO 0 ++ oblO 1) = fun b ↦ ∃ j < 2, b ∈ oblO j := by
    funext b
    exact propext ⟨fun h ↦ (List.mem_append.1 h).elim (fun h ↦ ⟨0, by decide, h⟩) fun h ↦ ⟨1, by decide, h⟩, fun ⟨j, hj, h⟩ ↦ obl_in hj b h⟩
  have hheld := own_of H hr
  rw [houts] at hheld
  have hob : ((obA : BitVec 64), SegRun.outBytes * 2) ∈ ownV := by simp [ownV, vecB, SegRun.outBytes]
  exact {
    sub := fun j hj x hx ↦ List.mem_append_right _ (obl_in hj x hx)
    fresh := fun j hj x hx e ↦ nd1.2.2 _ hob x (obl_in hj x hx) e.symm
    apart := by
      have e : SegRun.outsBlocks oblO 2 = oblO 0 ++ oblO 1 := rfl
      rw [e]
      exact live_disjoint H.so.apart nd1.2.1 fun b hb ↦ hlive b (List.mem_append_right _ hb)
    kitOff := fun j hj q hq ⟨b, hb, hin⟩ ↦ (H.so.ro_quiet (L.kit q hq)).2.2.2 (.inr ⟨b, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (obl_in hj b hb))), hin⟩)
    table := ⟨gH, table_of H, fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb), fun j hj x hx h ↦ nd1.2.2 x (List.mem_append_right _ h) x (obl_in hj x hx) rfl⟩
    cap := fr H 192 _ rfl (by decide) rfl
    held := ⟨hdV, [], hheld, rfl, rfl⟩
    counts := ⟨1, has_word hr 40 1 rfl (by decide) rfl, fun i hi ↦ has_word (outHas H hi).out 40 1 rfl (by decide) rfl⟩
    rows := fun j hj ↦ by
      have hal : roO j ≠ 0 ∧ (roO j).toNat % 8 = 0 ∧ (ckO j).toNat % 8 = 0 := by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
      have h := outRows_of (outHas H hj) (by omega) ⟨hal.1, hal.2.1⟩ hal.2.2
      unfold SegRun.OutRowsRan
      rw [ec_bs R]
      have hst : pred.stop ([5, 13, 21].getD (j + 1) 0) = .at 0 0 (5 + 8 * j + 8) := by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
      rw [hst]
      obtain ⟨y, hw, hc, hrows⟩ := seg_walk_from hj
      intro prog hp
      obtain ⟨rs, rh, h1, h2⟩ := h prog hp
      exact ⟨rs, rh, hrows prog rs h1, h2⟩ }

/-- **The state at `finish`**, 3625. -/
theorem finished (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : EndOf 21 ec σ d) (S : Warm ec P l (InRange pl 2128) σ (blV ++ (ownV ++ (oblO 0 ++ oblO 1))) d) :
    AtFin ec (St 0) (St 0) (St 5) pred 22 (ems 5) blV (ownV ++ (oblO 0 ++ oblO 1)) σ (ec).tb0 (machine ec 3625 d) := by
  let _ : ObPin := ⟨fun _ ↦ True, False⟩
  have hsg : segmentCount 22 (SegRun.Top.Ctx.threads ec) = 2 := ec_seg R
  have hT : SegRun.Top.Ctx.threads ec = 2 := R.threads
  have hb : Pass.bs 22 (SegRun.Top.Ctx.threads ec) = ProverAsm.Model.Segments.bounds 22 (segmentCount 22 2) := (ec_bs R).trans bounds_eq.symm
  have K := keep_of R E H
  have hlive : ∀ b ∈ ownV ++ (oblO 0 ++ oblO 1), b ∈ σ.live := fun b hb ↦ H.so.live_of_lv (List.mem_append_right _ hb)
  obtain ⟨g1, g2⟩ := H.env.2.consts _ List.mem_cons_self
  have iv : ∀ {b}, b ∈ vecB → b ∈ ownV ++ (oblO 0 ++ oblO 1) := fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)
  have w4 : ∀ o v : Nat, o % 8 + 4 ≤ 8 → o / 8 * 8 + 8 ≤ 2440 → (fW ec 21 (o / 8)).toNat / 256 ^ (o % 8) % 256 ^ 4 = v → WordAt d ((ec).R + BitVec.ofNat 64 o) 4 v := fun o v ↦ frp H o 4 v
  -- an output is as its segment left it
  have out : ∀ j < 2, ∀ (m : Mem GPow) (b : Bool), ((outK (5 + 8 * j)).1, mergedSeg m (outK (5 + 8 * j)) b, (outK (5 + 8 * j)).2.2) = outK (5 + 8 * j) := fun _ _ _ _ ↦ rfl
  have M : Merge.MergeAt ec 3625 (St 0) (St 0) (St 5) pred 22 (segmentCount 22 (SegRun.Top.Ctx.threads ec)) (ems 5) blV (ownV ++ (oblO 0 ++ oblO 1)) σ (ec).tb0 (machine ec 3625 d) := by
    rw [hsg]
    exact {
      base := base_of R E H 3625
      pass := ⟨St 5, pass5 rfl rfl hT, prepared.symm⟩
      passE := passE5 rfl rfl rfl hT rfl
      site := ⟨P, l, (site_of H S).1, fun _ ↦ (site_of H S).2⟩
      slots := ⟨_, slots_of H⟩
      env := H.env
      fit := K.fit
      pred := ⟨⟨1, cuA⟩, ⟨1, dsA⟩, ⟨0, 16⟩, (pred_of H).1, (pred_of H).2, fun b hb ↦ by
          rw [List.mem_singleton.1 (show b ∈ [(cuA, 8)] from hb)]
          exact iv (by simp [vecB]), fun b hb ↦ by
          rw [List.mem_singleton.1 (show b ∈ [(dsA, 8)] from hb)]
          exact iv (by simp [vecB]), fun b hb ↦ (by cases hb), fr H 480 _ rfl (by decide) rfl, fr H 256 _ rfl (by decide) rfl, fun ob L h1 h2 x hx e ↦ by
          obtain rfl : ob = obA := BitVec.eq_of_toNat_eq (h1.2.symm.trans (fr H 24 _ rfl (by decide) rfl).2)
          have hx : x ∈ [((cuA : BitVec 64), 8), (dsA, 8)] := hx
          have h3 := congrArg Prod.fst e
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact absurd h3 (show (cuA : BitVec 64) ≠ obA by decide)
          · exact absurd h3 (show (dsA : BitVec 64) ≠ obA by decide)⟩
      setup := ⟨by decide, fr H 224 _ rfl (by decide) rfl, fr H 312 _ rfl (by decide) rfl, fr H 952 _ rfl (by decide) rfl, fr H 248 _ rfl (by decide) rfl,
        w4 896 _ (by decide) (by decide) (by show (BitVec.ofNat 64 (F 2)).toNat / 256 ^ 0 % 256 ^ 4 = F 2; decide),
        w4 696 _ (by decide) (by decide) (by show (BitVec.ofNat 64 (N0 + 2 * 2 ^ 32)).toNat / 256 ^ 0 % 256 ^ 4 = N0; decide), w4 700 _ (by decide) (by decide) (by show (BitVec.ofNat 64 (N0 + 2 * 2 ^ 32)).toNat / 256 ^ 4 % 256 ^ 4 = 2; decide),
        w4 692 _ (by decide) (by decide) (by show (0 : BitVec 64).toNat / 256 ^ 4 % 256 ^ 4 = 0; decide)⟩
      bounds := by
        obtain ⟨bp, h1, h2, h3, h4, -⟩ := K.bounds
        rw [hsg] at h2 h3 h4 ⊢
        exact ⟨bp, h1, h2, h3, h4, fr H 424 _ rfl (by decide) rfl, fr H 72 _ rfl (by decide) rfl⟩
      model := ⟨(M (cellsK 21) 2, runK 5 5 5, #[]), [outK 5, outK 13], (M (cellsK 21) 2, runK 21 21 5, #[]), obA, oblO, {
        run := hb ▸ segs_run
        len := hsg.symm
        le := Nat.le_refl _
        merged := hb ▸ segs_merge
        fits := nofun
        objs := objs_held R E H (cells_held H) (fun i hi ↦ cellsK_at (Nat.le_trans (by decide) hi)) (by decide)
        outs := fun i g hg ↦ by
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hg
          have hi : i < 2 := hi
          have hO := outHas H hi
          have he : [outK 5, outK 13][i] = outK (5 + 8 * i) := by
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
          dsimp only
          rw [he, ite_eq_left hi, out i hi]
          obtain ⟨fx, fp, ctrl, tt, cp, nch, addr, h1, h2⟩ := fix_of hO
          exact ⟨⟨_, outAt_of hO (by omega) (by decide) g2.1, g2.2, g2.2, fun h ↦ absurd hi (Nat.not_lt.2 h)⟩,
            heap_of hO (by omega) (by decide) g2.1 g2.2 fun p hp ↦ ⟨_, ProverX64V3Clmul.Execute.SegWalk.Kit.group_mem_walkConsts, hp⟩, fx, fp, ctrl, tt, cp, nch, addr, h1, h2⟩
        held := { outs_held R E H with pin := trivial, links := False.elim }
        own := iv (by simp [vecB, SegRun.outBytes])
        base := fr H 24 _ rfl (by decide) rfl
        stop := fr H 104 _ rfl (by decide) rfl
        num := fr H 16 _ rfl (by decide) rfl }⟩
      ownLive := fun b hb ↦ ⟨hlive b hb, (H.so.apart.2.2 b (hlive b hb)).2.2.2.2.1⟩
      disj := K.disj
      objs := K.objs }
  exact M.atFin (Merge.countsSpec _)

end

/-- **P.08: all premises of `p08AppendCountFixup` hold together**, with two threads and two segments to append. -/
theorem p08_met : ∃ (_ : Host) (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (P : PoolPlace) (l0 : Nat → BitVec 64 × Nat) (z : StackParts) (kt kc ka kd ks kk ko kr kg Sf : Nat),
    c.threads = 2 ∧ segmentCount n c.threads = 2 ∧
    let Stp : MachineState → Prop := ProverX64V3Clmul.Runtime.FailStop (¬ yp.2.2.size ≤ yp.2.1.steps)
    AtFin c s t yp p n es' bl own σ tb st ∧ EntryHeld c ∧ AtSite c P σ l0 tb (bl ++ own) st.data.dmem ∧ z.Fit (c.S + WalkMem.walkFrame) P.Sd ∧
    NativeRustcX64.Placed SegmentsRun.code c.k ∧ NativeRustcX64.Placed ExecuteRunClosure02.code kt ∧
    NativeRustcX64.Placed FinishClosure2Closure0.code kc ∧ NativeRustcX64.Placed RowSetAppend.code ka ∧
    NativeRustcX64.Placed TraceRowsClosure0.code kd ∧ NativeRustcX64.Placed TraceRowsClosure03.code ks ∧
    NativeRustcX64.Placed TraceRowsClosure02.code kk ∧ NativeRustcX64.Placed DropGlue.RunVec2.oCode ko ∧
    NativeRustcX64.Placed DropGlue.RowSet.rsCode kr ∧ NativeRustcX64.Placed DropGlue.Seg.sCode kg ∧
    ClaimDrains c.rt P.Sd P.cell P.off ∧ 208 ≤ P.Sd ∧ c.rt.budget ≤ P.Sd ∧
    ReserveStopFew Stp (fun n ↦ yp.2.2.size ≤ yp.2.1.steps → n < 2 ^ 52) coreReserveSym 200 8 c.rt z.Sr ∧ MemcpySpec c.rt z.Sm ∧ RustAllocSpec c.rt z.Sa ∧
    GrowOneStopFor Stp eventGrowOneSym 32 8 c.rt z.Sap ∧ MallocSpec c.rt z.Sap ∧
    ReserveStopFor Stp coreReserveSym 24 8 c.rt z.Sap ∧ TlsGetAddrSpec c.rt z.Sap (P.tbs 0) ∧
    PltJmp "__tls_get_addr" ∧ FreeSpec c.rt z.Sap ∧ FreeSpec c.rt Sf ∧ Sf + 80 ≤ z.Sap := by
  obtain ⟨_, c, tls, off, Sw, P, l, R, hB, S0⟩ := real_exists
  obtain ⟨σ0, xb, d0, E, S1, -⟩ := entry_of R (warm_carried R.layout) S0
  obtain ⟨σ, d, H, S⟩ := join_of R E (E.warm S1) 21
  obtain ⟨hS, L⟩ := E.lib R
  have hrt : c.rt = wrt 1312 := by
    obtain ⟨B, e⟩ := R.rt
    obtain rfl : B = 1312 := by rw [e] at hB; exact hB
    exact e
  have hst : c.S = 8000 := R.stack.trans (by rw [hB])
  obtain ⟨A, hh⟩ := site_of H S
  have h0 : P.tbs 0 = tls := S.site.2.1.trans ((congrFun E.ok.so.threads.1 0).trans R.tls0)
  have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := R.lib.finish.scr.trans hh.fit.symm
  have hcell : P.cell = tls + addrOf workerIdDtpoffLabel := by
    have h1 : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := A.ready.1.2.2.2.2.1
    rw [h1, h0]
  have hR := R.runtime
  rw [hB, hrt] at hR
  have hw := R.worker
  rw [hB] at hw
  have hS8 : (call2 c σ0 d0).S = 8000 := hst
  obtain ⟨kt, kc, ka, kd, ks, kk, ko, kr, kg, Sf, z, hz, hrest⟩ := p08_callees ((St 5).2.2.size ≤ (St 5).2.1.steps) R.linked.segRun R.linked.extra hR hw
  refine ⟨_, call2 c σ0 d0, St 0, St 0, St 5, pred, 22, ems 5, blV, ownV ++ (oblO 0 ++ oblO 1), σ, _, machine (call2 c σ0 d0) 3625 d, { P with Sd := 7440 + SegRun.workerFrame, off := off }, l, z, kt, kc, ka, kd, ks, kk, ko, kr, kg, Sf,
    R.threads, ec_seg R, finished R E H S, entryHeld_of_pre hS.toSegRunPre, ⟨A.toPoolSite.withPlace (by rw [hS8]; decide) ho, A.inTask, A.clear⟩, by rw [hS8]; exact hz, R.lib.code, ?_⟩
  rw [show (call2 c σ0 d0).rt = wrt 1312 from hrt]
  dsimp only
  rw [h0, hcell]
  exact hrest

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch

#guard_axioms ProverX64V3Clmul.Runtime.Witness.Joint.Launch.finished
#guard_axioms ProverX64V3Clmul.Runtime.Witness.Joint.Launch.p08_met
