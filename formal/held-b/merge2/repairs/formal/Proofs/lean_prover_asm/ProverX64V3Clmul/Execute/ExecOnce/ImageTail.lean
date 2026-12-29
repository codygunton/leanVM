module

public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.FinishSiteTail
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Execute.ErrConsts
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.ContractTail
public import ProverX64V3Clmul.Execute.ExecOnce.Image
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Field.Inv.Call
public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Pool.FinishCall.CutTail
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `segments::run`'s precondition from the linked image and the caller's state

`SegRunPre` mixes three kinds of fact:

- what the linked image's read-only data holds (`SegRunImage`): the walk's jump tables and
  constants (`JtAt`, `WalkConsts`, `KECCAK`'s tables and `place_value`'s pools among them), the
  hints' lookups, `FROBENIUS` and `TABLE`'s closure's vtable, the strings `ExecError::new` reads,
  `segments::run`'s pools (`runRoData`) and its other read-only objects (`SegRunRoAt`), and the
  layout facts between labels (`ConstsOffTable`, the static group apart from the seeds' pool).
  These hold in any memory that agrees on their regions (`segRunImageRegions`) and keeps the
  mapped bytes (`SegRunImage.of_agree`), so a caller that takes them at its entry keeps them to
  the call;
- where those regions lie at the call (`SegRunPlaced`): data memory off the call's stack, none of
  them the runtime's, written by the run or a dispatch, or `TABLE`'s;
- the caller's state (`SegRunCaller`): the runtime, the registers, the objects, the plan, the
  pool, `TABLE`.

`SegRunPre.of_image` builds the precondition from the three. Its caller, `execute_once` at
`segments::run`'s call, owes `SegRunImage` (from the image's read-only data, carried from its
entry), `SegRunPlaced` and `SegRunCaller` (from its state at the call).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan ExecError PlanWF WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)
@[expose] public section
/-- **The image's data stay** in memory that keeps the mapped bytes and agrees on their regions. -/
theorem SegRunImage.of_agree [Host] {d d' : DataMem} (h : SegRunImage d)
    (hag : ∀ p, InRegions segRunImageRegions p → d'.get? p = d.get? p) : SegRunImage d' := by
  have sub : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) →
      ∀ p, InRegions rs p → d'.get? p = d.get? p :=
    by intro rs hs p hp; obtain ⟨r, hr, hq⟩ := hp; exact hag p ⟨r, hs r hr, hq⟩
  have ro := sub (rs := roData) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr)))
  have cr := sub (rs := constRegs) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hr)))
  have er := sub (rs := errConstRegions) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have rr := sub (rs := ProverAsm.Statement.tableRegions runRoData) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_right _ hr)
  have sr := sub (rs := segRunRoRegions) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_right _ (List.mem_append_left _ hr)
  -- A word inside one of `segRunRoRegions`.
  have sw : ∀ {r : Region}, r ∈ segRunRoRegions → ∀ {o n v : Nat}, o + n ≤ r.2 →
      WordAt d (r.1 + BitVec.ofNat 64 o) n v → WordAt d' (r.1 + BitVec.ofNat 64 o) n v :=
    fun {_} hr {_ _ _} hon hw ↦ ProverX64V3Clmul.Hints.WordAt.of_agreeIn hw hon fun p hp ↦
      sr p ⟨_, hr, hp⟩
  -- Bytes at the start of one of `segRunRoRegions`.
  have sb : ∀ {r : Region}, r ∈ segRunRoRegions → ∀ {bs : List UInt8}, bs.length ≤ r.2 →
      BytesAt d r.1 bs → BytesAt d' r.1 bs :=
    fun {_} hr {_} hl hb ↦ ProverX64V3Clmul.Hints.BytesAt.of_agree hb fun _ hi ↦
      sr _ ⟨_, hr, ProverX64V3Clmul.Hints.inRange_off0 (by omega)⟩
  have hvt : (addrOf SegRun.segWorkerVt, vtableCall + 8) ∈ segRunRoRegions :=
    List.mem_append_left _ List.mem_cons_self
  have htb : (addrOf SegRun.Args.emptyTableLabel, 32) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hlow : (addrOf SegRun.ownLowLabel, 4) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hfix : ((Kraken.label! fixVt).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hcnt : ((Kraken.label! cntVt).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hjt : (addrOf fixupsJT, 24) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hsj : ∀ t < 2, (addrOf (SegRun.segJtLabel t), 4 * (SegRun.segJtTargets t).length) ∈
      segRunRoRegions := fun t ht ↦ by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact segRunRoRegions_of_segJt List.mem_cons_self
    · exact segRunRoRegions_of_segJt (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨⟨v0, v8, v16, v24, v32, v40⟩, ⟨t0, tz⟩, hc, hl, ⟨f40, fnw, c40, cnw, jt, jtl⟩,
    ⟨av, tnw, toff⟩, sjt⟩ := h.segRo
  refine ⟨fun k hk' ↦ jtAt_of_agree (h.jt k hk') ro, walkConsts_of_agree h.wconsts ro,
    fun l hl' ↦ ⟨ProverX64V3Clmul.Hints.BytesAt.of_agree (h.lookups l hl').1 fun i hi ↦ cr _
      ⟨(addrOf l, 16), List.mem_append_left _ (List.mem_map_of_mem hl'),
        ProverX64V3Clmul.Hints.inRange_off0 (by simpa [Field.Inv.spillBytes] using hi)⟩,
      (h.lookups l hl').2⟩,
    fun j hj ↦ Field.Inv.tableAt_of_same h.frob hj fun i hi ↦ cr _
      ⟨(addrOf Field.Inv.frobLabel, 6144), List.mem_append_right _ List.mem_cons_self,
        ProverX64V3Clmul.Hints.inRange_off0 hi⟩,
    ⟨h.vtable.1.of_agree fun i hi ↦ cr _
      ⟨(addrOf vtableLabel + 32#64, 8), List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self), ProverX64V3Clmul.Hints.inRange_off0 hi⟩,
      h.vtable.2⟩,
    h.constsOffTable, errBytesAt_of_agree h.errBytes er,
    fun t ht ↦ ⟨ProverX64V3Clmul.Hints.BytesAt.of_agree (h.runRo t ht).1 fun i hi ↦ rr _
      ⟨_, List.mem_map_of_mem ht, ProverX64V3Clmul.Hints.inRange_off0 hi⟩, (h.runRo t ht).2⟩,
    ⟨⟨?_, sw hvt (o := 8) (by simp [vtableCall]) v8, sw hvt (o := 16) (by simp [vtableCall]) v16,
      sw hvt (o := 24) (by simp [vtableCall]) v24, sw hvt (o := 32) (by simp [vtableCall]) v32,
      sw hvt (o := vtableCall) (by simp) v40⟩,
      ⟨?_, fun i hi ↦ sw htb (o := 8 * (i + 1)) (by show 8 * (i + 1) + 8 ≤ 32; omega) (tz i hi)⟩,
      fun q hq ↦ ⟨sb (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hq))) ?_
        (hc q hq).1,
        (hc q hq).2⟩,
      sb hlow (by simp) hl,
      ⟨wordAt_of_agree0 f40 (le_refl 8) (fun p hp ↦ sr p ⟨_, hfix, hp⟩), fnw,
        wordAt_of_agree0 c40 (le_refl 8) (fun p hp ↦ sr p ⟨_, hcnt, hp⟩), cnw,
        fun i hi ↦ Exists.elim (jt i hi) fun v hv ↦
          ⟨v, sw hjt (o := 4 * i) (by show 4 * i + 4 ≤ 24; omega) hv.1, hv.2⟩, jtl⟩,
      ⟨fun v hv ↦ ⟨wordAt_of_agree0 (av v hv).1 (le_refl 8) fun p hp ↦
          sr p ⟨_, segRunRoRegions_of_append (mem_appendRoRegions_vt hv), hp⟩, (av v hv).2⟩,
      tnw, sw (segRunRoRegions_of_append mem_appendRoRegions_tls) (o := 8) (by simp) toff⟩,
      fun t ht j hj ↦ Exists.elim (sjt t ht j hj) fun v hv ↦
        ⟨v, sw (hsj t ht) (o := 4 * j)
          (by show 4 * j + 4 ≤ 4 * (SegRun.segJtTargets t).length; omega) hv.1, hv.2⟩⟩,
    h.groupPool, h.segPools.of_agree (sub fun r hr ↦ by
      unfold segRunImageRegions
      exact List.mem_append_right _ (List.mem_append_right _ hr))⟩
  · exact wordAt_of_agree0 v0 (by simp [vtableCall]) fun p hp ↦ sr p ⟨_, hvt, hp⟩
  · exact wordAt_of_agree0 t0 (by simp) fun p hp ↦ sr p ⟨_, htb, hp⟩
  · simp only [SegRun.Args.argsConsts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
end
end ProverX64V3Clmul.Execute.ExecOnce
