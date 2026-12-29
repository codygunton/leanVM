module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.ExecOnce.Image
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# `segments::run` (x86-64): its precondition across writes on its stack

The serial part's cuts hold `segments::run`'s precondition on the entry's machine with the current
memory (`SegRunPre` at `c.virt d`). The code between two calls writes its frame. `SegRunPre.onStack`:
the precondition stays when memory changes on the call's stack only, since nothing it reads is there.
`objsAt_agree`: the objects where memory agrees on their bytes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr TableMem inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Commit.X64 (not_inRange_of_apart' InRange.exists)

public section

/-- **The objects stay** (`ObjsAt`) where memory agrees on their bytes, their blocks, the shared
reads and, if the links' table is empty, its static group (`hG`, apart from the `Mem` and its pages). -/
theorem objsAt_agree {K : MemWalkKit} {d d' : DataMem} {ma ra la : BitVec 64} {x : WalkState GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}
    (h : WalkMem.ObjsAt K d ma ra la x es bl)
    (hD : ProverAsm.Statement.TranscriptTier.Disjoint ((ma, memBytes) :: bl))
    (hG : ∀ ctrl : BitVec 64, WordAt d (ma + 696#64) 8 ctrl.toNat → WordAt d (ma + 704#64) 8 0 →
      NoWrap ctrl 16 ∧ BytesAt d ctrl (List.replicate 16 0xFF) ∧
        (∀ r ∈ (ma, memBytes) :: bl, Apart ctrl 16 r.1 r.2) ∧
        ∀ q, InRange ctrl 16 q → d'.get? q = d.get? q)
    (hma : ∀ q, InRange ma memBytes q → d'.get? q = d.get? q)
    (hra : ∀ q, InRange ra 288 q → d'.get? q = d.get? q)
    (hla : ∀ q, InRange la 24 q → d'.get? q = d.get? q)
    (hbl : ∀ q, InRegions bl q → d'.get? q = d.get? q)
    (hrd : ∀ q, K.reads q → d'.get? q = d.get? q) : WalkMem.ObjsAt K d' ma ra la x es bl := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, rfl, hF⟩ := h
  have hin : ∀ L : List Region, (∀ r ∈ L, r ∈ hm.blocks x.1 ++ hs.block 40 ++ hc.block 4 ++
      rowSetBlocks rh ++ hk.block lanesBytes) → ∀ q, InRegions L q → d'.get? q = d.get? q :=
    fun L hL q ⟨r, hr, hq⟩ ↦ hbl q ⟨r, hL r hr, hq⟩
  have hra' : ∀ o i, o + i < 288 → d'.get? (ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    hra _ (ProverX64V3Clmul.Hints.inRange_off h)
  obtain ⟨w1, w2⟩ := links_words hM
  have hG' : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt d hm.ctrl (List.replicate 16 0xFF) ∧
      (∀ r ∈ (ma, memBytes) :: (hm.blocks x.1 ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++
        hk.block lanesBytes), Apart hm.ctrl 16 r.1 r.2) ∧
      ∀ q, InRange hm.ctrl 16 q → d'.get? q = d.get? q := fun h0 ↦ by
    rw [h0] at w2
    exact hG hm.ctrl w1 w2
  refine ⟨hm, hs, ent, hc, pcs, rh, hk, ?_, ?_, fun i hi ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, rfl, hF⟩
  · refine hM.agree ⟨fun r hr ↦ hD.1 r ?_, hD.2.sublist ?_⟩
      (fun h0 ↦ ⟨(hG' h0).1, (hG' h0).2.1⟩) (fun h0 q hq ↦ (hG' h0).2.2.1 q ?_) fun q hq ↦ ?_
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (by simp [hr])
    · simp only [List.append_assoc]
      exact List.Sublist.cons_cons _ (List.sublist_append_left _ _)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · have h : q ∈ hm.blocks x.1 :=
          (hm.blocks_perm x.1).mem_iff.mpr (List.mem_append_left _ hq)
        exact List.mem_cons_of_mem _ (by simp [h])
    · rcases hq with ⟨r, hr, hq⟩ | ⟨h0, hq⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hma q hq
        · exact hin (hm.blocks x.1) (fun r hr ↦ by simp [hr]) q ⟨r, hr, hq⟩
      · exact (hG' h0).2.2.2 q hq
  · exact hR.agree (AgreeAt.of_inRange hra)
      (fun i hi j hj ↦ hin (hs.block 40) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi hj))
      fun i hi j hj ↦ hin (hc.block 4) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.counts hi hj)
  · exact K.entries_frame d d' _ _ (hE i hi).1 hrd
  · exact (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ hin (hs.block 40)
      (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi (by omega))
  · exact WordAt.of_agree h240 fun i hi ↦ hra' 240 i (by omega)
  · refine hRS.agree (fun i hi ↦ hra' 48 i (by omega)) fun j hj i hi k hk' ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip rowBytes).length := by simp [hRS.1, rowBytes]; omega
    refine hin ((rh[j]'hj).outer.block 24) (fun r hr ↦ ?_) _ (vec_elem_in hn.1 hi hk')
    have hrs : r ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hr⟩
    simp [hrs]
  · exact SegWalk.VecHdrAt.agree hV (AgreeAt.of_inRange hla)
  · refine K.held_move d d' _ _ _ _ _ _ hH (fun i hi ↦ hra' 48 i (by omega)) fun q hq ↦ ?_
    rcases hq with hq | hq
    · exact hla q hq
    · exact hin _ (fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr <;> simp [hr]) q hq

variable [Host] {c : Ctx} {σ : RtState} {lv bl : List Region} {tb : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- **The image's read-only data at a cut**, from `segments::run`'s precondition there. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.image
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    SegRunImage d where
  jt := h.jt
  wconsts := h.wconsts
  lookups l hl := ⟨(h.consts.1.1 l hl).1, (h.consts.1.1 l hl).2.1⟩
  frob := h.consts.1.2.1.1
  vtable := h.consts.2.1
  constsOffTable := h.consts.2.2.2
  errBytes := h.errConsts.1.1
  runRo t ht := (h.runRo.1 t ht).1
  segRo := h.segRo.1
  groupPool := h.segRo.2.2
  segPools := h.segPools.1

end

end ProverX64V3Clmul.Execute.SegRun.Top
