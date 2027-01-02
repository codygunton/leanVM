import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.AtLaunch
import ProverAsm.Heavy

/-!
# A claim of the segments' dispatch at the launch

At the launch of the loop (`AtLaunch.lean`) the calling thread takes both segments in one claim: it calls the worker from below the frame of `segments::run`.

- `AtClaim`: a claim's entry, with the data of the job that the example needs;
- **`claim_of`**: there is one, in the launch's memory.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segmentCount)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Worker (SegJob EntryAt)
open Frozen.P06
open Cells1216 (wf)

/-- **The claim of both segments of the job `j` at its entry** `m`, the memory `e` at the dispatch. `free`: the heap that the library still has is none of the claim's bytes. -/
structure AtClaim [Host] (rt : Runtime) (j : SegJob GPow) (e : DataMem) (J : BitVec 64 → Prop) (m : MachineData) : Prop where
  ok : j.Ok e J
  entry : EntryAt j e J ⟨0, 2, 0⟩ m
  narrow : j.Narrow e
  free : ∀ q : BitVec 64, 0x12060800 ≤ q.toNat → q.toNat < 0x20000000 → ¬ J q ∧ ¬ scratchRet m j.Sd q ∧ ¬ AnyGot q
  stack : j.S = rt.budget + 6128
  plan : j.plan = thePlan
  state : j.s = St 5
  pred : j.p = pred
  bounds : j.bs = [5, 13, 21]
  counts : j.pcs = 1
  kit : ∃ reads Ent, j.K = SegWalk.Kit.workerKit reads Ent ∧ ∀ q, plR q → reads q
  block : Has e (pl, 2128, wf pW)
  /-- The plans' block is off the table of the powers. -/
  offTable : ∀ q, plR q → ¬ InRange j.E.ga ProverX64V3Clmul.Hints.gpowBytes q ∧ ¬ InRegions (j.F e) q
  base : m.fsBase = Host.tp

section
variable [Host] {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {σ0 σ : RtState} {xb : List Region} {d0 d : DataMem}

local notation "ec" => call2 c σ0 d0

/-- The machine at the worker's entry, called from the frame of `segments::run` for both segments. -/
def claimMachine (e : SegRun.Top.Ctx) (env : BitVec 64) (d : DataMem) : MachineData :=
  { e.m0 with
    regs := { e.m0.regs with rsp := ⟨e.R - 8#64⟩, rdi := ⟨env⟩, rsi := ⟨0⟩, rdx := ⟨2⟩ }
    df := false
    dmem := d }

/-- **The claim's entry.** -/
theorem claim_of (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : LaunchOf ec σ d) (S : Warm ec P l (InRange pl 2128) σ (blV ++ (ownV ++ [])) d) (hh : HeapInv σ d 0x12060800) :
    ∃ j J m, AtClaim c.rt j d J m := by
  have seed := launched R E H
  obtain ⟨pg, r, L⟩ := lin_fixed (callFacts R E) seed
  obtain ⟨hc, hd, ha, hpv, hs, hcv, ent, pcs, hH⟩ := L.hdrs
  have W := warm_of R E H S
  have hsg : segmentCount 22 (SegRun.Top.Ctx.threads ec) = 2 := ec_seg R
  obtain ⟨v, hv, hyp⟩ := L.launch.pass
  have hok := Prep.launchJob_ok (S := c.rt.budget + 6128) L hH (Prep.launch_room (launchSeed_counts seed) hv hyp)
  have hq := fun q h ↦ Prep.launch_quiet (S := c.rt.budget + 6128) L hH W.place W.reads.1 (q := q) h
  have so := L.sofar
  let m := claimMachine ec (Prep.launchJob ec (c.rt.budget + 6128) (St 5) pred 22 obA pg r blV (ownV ++ []) hc hd ha hpv hs hcv ent pcs).E.env d
  have rt1 : RtPre c.rt (c.S + WalkMem.walkFrame) σ m := Sofar.rtPre_callee (c := ec) (m := m) so rfl
  have hle : c.rt.budget + 6128 + SegRun.workerFrame ≤ c.S + WalkMem.walkFrame := by
    rw [R.stack]
    show c.rt.budget + 6128 + 2096 ≤ c.rt.budget + 6688 + 2688
    omega
  have hrsp : rspOf m = (ec).R - 8#64 := rfl
  obtain ⟨n1, n2, n5, n3, n4⟩ := so.toNats
  have sub : ∀ q, scratchRet m (c.rt.budget + 6128 + SegRun.workerFrame) q → scratchRet m (c.S + WalkMem.walkFrame) q := fun q h ↦ by
    unfold scratchRet InRange at *
    have := rt1.1.1
    have := rt1.1.2.1
    bv_omega
  have low : ∀ q, scratchRet m (c.S + WalkMem.walkFrame) q → ∀ i, 24 ≤ i → i < 2448 → (ec).R + BitVec.ofNat 64 i ≠ q := fun q h i h1 h2 e ↦ by
    subst e
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff rt1.1.1 rt1.1.2.1, hrsp, n2, BitVec.toNat_add, n5, BitVec.toNat_ofNat] at h
    unfold NoWrap at n4
    have hz : 2448 ≤ (rspOf (ec).m0).toNat := Nat.le_trans (Nat.le_trans (Nat.le_add_right 2448 _) (Nat.le_add_left _ _)) n3
    omega
  have frame : ∀ i < 2448, scratchRet (ec).m0 ((ec).S + segRunFrame) ((ec).R + BitVec.ofNat 64 i) := fun i hi ↦
    (frame_stack so.rtPre.1.1 (Nat.le_refl _) (ProverAsm.Runtime.inRange_add hi)).1
  refine ⟨_, _, m, {
    ok := hok
    entry := {
      lt := by decide
      le := Nat.le_of_eq hsg.symm
      rdi := rfl
      rsi := rfl
      rdx := rfl
      stack := ProverAsm.Runtime.StackOk.down rt1.1 hle
      align := (so.callRule L.layout hrsp rfl).1
      off := fun q h hJ ↦ ?_
      df := rfl
      got := ⟨fun l hl ↦ ⟨(rt1.2.2.2.2.1.1 l hl).1, (rt1.2.2.2.2.1.1 l hl).2.1⟩, fun q h l hl i hi hin ↦ ?_⟩
      mapped := fun q hJ ↦ ?_
      hole := fun q hq ↦ so.hole q hq (L.layout.hole q hq)
      same := fun _ _ ↦ rfl }
    narrow := Prep.launch_narrow L hH loop_short.1 loop_short.2 loop_room
    free := fun q h1 h2 ↦ ?_
    stack := rfl
    plan := rfl
    state := rfl
    pred := rfl
    bounds := ec_bs R
    counts := ?_
    kit := ⟨_, _, rfl, fun _ h ↦ .inl h⟩
    block := H.plan
    base := R.base
    offTable := fun q hp ↦ ?_ }⟩
  · rcases hq q hJ with ⟨i, h1, h2, h3⟩ | h3
    · exact low q (sub q h) i h1 h2 h3
    · refine h3.1.stk ?_
      have h := sub q h
      show ProverX64V3Clmul.Pool.FinishCall.stk (ec).R (c.S + WalkMem.walkFrame) q
      unfold ProverX64V3Clmul.Pool.FinishCall.stk
      unfold scratchRet InRange at h
      unfold InRange
      rw [hrsp] at h
      have := rt1.1.1
      have := rt1.1.2.1
      rw [hrsp] at *
      bv_omega
  · have e : gotAddr l + BitVec.ofNat 64 i = q := by
      unfold InRange at hin
      bv_omega
    exact rt1.2.2.2.2.2 l hl i hi (e ▸ sub q h)
  · rcases hq q hJ with ⟨i, h1, h2, rfl⟩ | h3
    · obtain ⟨k, hk, e⟩ := ProverAsm.Commit.X64.InRange.exists (frame i h2)
      have := so.rtPre.1.2.2 k hk
      rw [e]
      exact this
    · exact h3.1.m
  · have ho := (hh.free q h1 h2).1
    refine ⟨fun hJ ↦ ?_, fun h ↦ rt1.2.2.2.1 q (sub q h) ho, fun ⟨l, hl, hin⟩ ↦ ?_⟩
    · rcases hq q hJ with ⟨i, -, hi, rfl⟩ | h3
      · exact so.rtPre.2.2.2.1 _ (frame i hi) ho
      · exact h3.1.off.1 ho
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      exact (rt1.2.2.2.2.1.1 l hl).2.2 i hi ho
  · have h1 := hH.run.counts.2.2.1
    have h2 := L.now.countsLen
    rw [show (ec).ra + 24#64 + 16#64 = (ec).ra + 40#64 by rw [BitVec.add_assoc]; rfl] at h1
    exact h1.2.symm.trans h2.2
  · have hnot : (pl, 2128) ∉ objB := fun h ↦ (E.ok.objsIn _ h).2 (List.mem_singleton_self _)
    have hb : (pl, 2128) ∈ σ.live := H.so.swap.keeps _ (E.ok.live (E.blocks _ (List.mem_cons_self ..))) hnot
    refine ⟨fun h ↦ (so.live_safe hb hp).2 ?_, fun ⟨b, h, hin⟩ ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
      have hi : i < 648 := hi
      have := frame (1744 + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · have h1 : b ∈ r.gh.blocks r.t := by
        have h : b ∈ SegWalk.Kit.gBlocksOf (Prep.launchReads ec r) (machine ec 2006 d).data.dmem ((ec).R + 1744#64) (St 5).1.g := h
        rw [← L.table, Prep.launch_gBlocks L.layout L.sofar L.now fun _ _ ↦ rfl] at h
        exact h
      have h2 := L.now.tableOwn b h1
      have e := ProverX64V3Clmul.Pool.FinishCall.live_eq so.apart (so.live_of_lv (List.mem_append_right _ h2)) hb hin hp
      subst e
      rcases List.mem_append.1 h2 with h2 | h2
      · rcases List.mem_append.1 h2 with h2 | h2
        · exact absurd h2 (by decide)
        · exact hnot (by unfold objB; simp only [List.mem_append]; exact .inl (.inl (.inr h2)))
      · cases h2

end

#guard_axioms claim_of

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
