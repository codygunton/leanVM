module

public import ProverAsm.Whir.Open.Calls.DispChunks
public import ProverX64V3Clmul.Whir.FoldLanes.Contract
import ProverX64V3Clmul.Whir.FoldLanes.Run
import ProverAsm.Heavy

/-!
# `fold_lanes`' job without the GOT slot of `memset` in its data (x86-64)

The dispatch gives the GOT slots to each claim by itself (`GotSeen`), and its bytes of a job are off them. `foldQ`: `foldLanesJob` without that slot. `foldQ_run`: its contract, from `foldLanes_run`. `foldQ_ok`.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.FoldLanes
open ProverAsm.Statement.Commit (KsAt)
open ProverAsm.Whir.Open (GotRun run_wider)

@[expose] public section

/-- **The job**, its buffer off the slot of `memset`. -/
def foldQ [Kraken.Labels] (A : FoldLanesAt) (es : List (E × List K)) (n : Nat) : ChunkJob where
  toChunkEnv := A.toChunkEnv
  sz := 24
  w := 512
  n := n
  Rd p := InRange A.cl 8 p ∨ InRange A.u 8 p ∨ InRange (A.lv + 8#64) 16 p ∨ InRange A.lp (40 * es.length) p ∨
    (∃ i < es.length, InRange (A.sp i) (8 * (laneOf es i).length) p) ∨ InRange (addrOf ".LCPI669_0") 32 p
  Src d := (WordAt d A.cl 8 A.u.toNat ∧ WordAt d A.u 8 A.lv.toNat ∧ WordAt d (A.lv + 8#64) 8 A.lp.toNat ∧ WordAt d (A.lv + 8#64 + 8#64) 8 es.length ∧
      TabAt d ".LCPI669_0" (shuffle ++ shuffle)) ∧
    (∀ i < es.length, BytesAt d (A.lp + BitVec.ofNat 64 (40 * i)) (wtOf es i).toBytes ∧
      WordAt d (A.lp + BitVec.ofNat 64 (40 * i + 24)) 8 (A.sp i).toNat ∧ WordAt d (A.lp + BitVec.ofNat 64 (40 * i + 32)) 8 ((laneOf es i).length / 8) ∧
      KsAt d (A.sp i) (laneOf es i)) ∧
    (NoWrap A.cl 8 ∧ NoWrap A.u 8 ∧ NoWrap (A.lv + 8#64) 16 ∧ NoWrap A.lp (40 * es.length) ∧ ∀ q, InRange A.base (24 * n) q → ¬ InRange (gotAddr "memset") 8 q) ∧
    8 ∣ n ∧ ∀ i < es.length, 8 ∣ (laneOf es i).length ∧ n ≤ (laneOf es i).length
  new _ j i := (sumE es es.length j).toBytes.getD i 0

end

public section

theorem foldQ_ok [Kraken.Labels] (A : FoldLanesAt) (es : List (E × List K)) (n : Nat) : (foldQ A es n).Ok where
  size := show 0 < 24 by decide
  new _ _ _ _ _ _ _ _ := rfl
  src d d' h hr := by
    obtain ⟨⟨h1, h2, h3, h4, t⟩, he, ⟨n1, n2, n3, n4, n5⟩, hs⟩ := h
    have R1 := fun p (hp : InRange A.cl 8 p) ↦ hr p (.inl hp)
    have R2 := fun p (hp : InRange A.u 8 p) ↦ hr p (.inr (.inl hp))
    have R3 := fun p (hp : InRange (A.lv + 8#64) 16 p) ↦ hr p (.inr (.inr (.inl hp)))
    have R4 := fun p (hp : InRange A.lp (40 * es.length) p) ↦ hr p (.inr (.inr (.inr (.inl hp))))
    refine ⟨⟨word_agree0 R1 n1 (by decide) h1, word_agree0 R2 n2 (by decide) h2, word_agree0 R3 n3 (by decide) h3, word_agree R3 n3 8 (by decide) h4,
      ⟨bytes_agree (N := 32) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr hp)))))) (by decide) t.1, t.2⟩⟩,
      fun i hi ↦ ?_, ⟨n1, n2, n3, n4, n5⟩, hs⟩
    obtain ⟨p1, p2, p3, p4⟩ := he i hi
    refine ⟨fun o ho ↦ ?_, word_agree R4 n4 _ (by omega) p2, word_agree R4 n4 _ (by omega) p3,
      ks_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inl ⟨i, hi, hp⟩)))))) p4⟩
    have ho' : o < 24 := ho
    simp only [NoWrap] at n4
    rw [R4 _ (by rw [add_ofNat_add, InRange, toNat_add_ofNat_sub _ (by omega)]; omega)]
    exact p1 o ho

/-- A byte that the trampoline reads is the job's or of the slot. -/
theorem foldQ_rd [Kraken.Labels] {A : FoldLanesAt} {es : List (E × List K)} {n : Nat} {q : BitVec 64} (h : (foldLanesJob A es n).Rd q) : (foldQ A es n).Rd q ∨ InRange (gotAddr "memset") 8 q := by
  rcases h with h | h | h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr h)))))
  · exact .inr h

theorem foldQ_reads [Kraken.Labels] {A : FoldLanesAt} {es : List (E × List K)} {n : Nat} {q : BitVec 64} (h : (foldLanesJob A es n).Reads q) : (foldQ A es n).Reads q ∨ InRange (gotAddr "memset") 8 q :=
  h.elim (fun h ↦ .inl (.inl h)) fun h ↦ (foldQ_rd h).imp_left .inr

/-- **The contract**, by `foldLanes_run`. -/
theorem foldQ_run [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure1Closure0Closure0.code k) {rt : Runtime} {S T : Nat} {vt cell : BitVec 64} {A : FoldLanesAt} {es : List (E × List K)} {n : Nat}
    {Stp : MachineState → Prop} (hS : frame + rt.budget ≤ S) : GotRun (foldQ A es n) rt S T vt cell (Kraken.label! foldLanesLabel) Stp := by
  intro c hc m ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ hg
  obtain ⟨g1, g2⟩ := hg.1 "memset" (by simp [runtimeSyms])
  obtain ⟨s1, s2, ⟨n1, n2, n3, n4, n5⟩, s4⟩ := p8.src
  have got : ∀ {q}, InRange (gotAddr "memset") 8 q → CallGot q := fun h ↦ ⟨"memset", by simp, h⟩
  have hi : (foldLanesJob A es n).ChunkInv m.dmem :=
    ⟨p8.data, p8.cl, p8.view, p8.base, p8.widthAt, p8.len, p8.width, p8.noWrap, p8.mapped, p8.fits, fun p ho hr ↦ (foldQ_reads hr).elim (p8.apart p ho) (n5 p ho),
      ⟨⟨s1.1, s1.2.1, s1.2.2.1, s1.2.2.2.1, s1.2.2.2.2, g1⟩, s2, ⟨n1, n2, n3, n4, g2⟩, s4⟩⟩
  refine run_wider (fun q hq ↦ ?_) (foldLanes_run k hp rt S T vt cell A es n Stp hS c hc m ⟨p1, p2, p3, p4, p5, fun p hs hb ↦ ?_, p7, hi, p9, p10⟩ hg)
  · exact hq.imp_left fun h ↦ (foldQ_reads h).imp_right got
  · refine hb.elim (fun h ↦ (foldQ_reads h).elim (fun h ↦ p6 p hs (.inl h)) fun h ↦ ?_) fun h ↦ p6 p hs (.inr h)
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
    exact hg.2 _ hs "memset" (by simp [runtimeSyms]) i hi (by unfold InRange; simp)

#guard_axioms foldQ_ok
#guard_axioms foldQ_run

end

end ProverAsm.Whir.Rec.Zero
