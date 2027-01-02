module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Dispatch
public import ProverAsm.Runtime.ClaimAlloc
import ProverX64V3Clmul.KeccakGkr.OpenFolds.Claims
import ProverAsm.Runtime.RegsIn
import ProverAsm.Runtime.RunKept
import ProverAsm.Heavy

/-!
# `step_sums`' sums job as claims on slots without blocks (x86-64)

A dispatch where the calling thread may run the job itself takes the claims in the form `ClaimRunSlots`. The sums' claims allocate nothing and call nothing of the runtime.

- `sumsQ`: what a claim leaves, from the memory `e` at the dispatch's start: its chunks as its effect leaves them;
- `sums_use`, `sums_claims`: the claims share nothing, and each one's confined walk, from `ClaimRunIn`;
- `sums_end`: on a buffer of zeros, the claims of a tiling leave the model's sums.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverAsm.Statement (F192At)

@[expose] public section

/-- **What claim `c` leaves**, from the memory `e` at the dispatch's start: no block, and its chunks as its effect on `e` leaves them. -/
def sumsQ (y : Layout) (e : DataMem) (c : Claim) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop := bs = [] ∧ ∀ q, regionsW y.reg y.tasks c q → d.get? q = (y.eff c e).get? q

end

public section

variable {y : Layout} {e e0 d : DataMem} {T : Nat}

/-- The chunks are tasks on disjoint regions; the buffer leaves room for a word off it. -/
theorem sums_regions (hnw : NoWrap y.buf (24 * y.N)) (h9 : 24 * y.N + 8 ≤ 2 ^ 64) : TaskRegions y.elEff y.elReg y.N (y.buf + BitVec.ofNat 64 (24 * y.N)) :=
  y.el_taskRegions hnw fun i hi h ↦ by
    unfold InRange at h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- **The claims share nothing.** -/
theorem sums_use [Kraken.Labels] (hinv : Inv y e0) (h9 : 24 * y.N + 8 ≤ 2 ^ 64) : SlotUse T y.tasks (Bytes y) Slots.none (fun _ ↦ Reads y) (regionsW y.reg y.tasks) (sumsQ y e0) e where
  apart c c' _ _ hra q hw h := by
    obtain ⟨h1, h2⟩ := regions_apartR (R := fun _ ↦ RdG y) ((sums_regions hinv.bufN h9).ranges y.ranges y.tasks) (fun _ t ht p hr hR ↦ by
      obtain ⟨x, -, -, hx, hr⟩ := hr
      exact hinv.sep p (y.elReg_buf hx hr) hR) hra q hw
    exact h.elim (fun h ↦ absurd h h1) fun h ↦ absurd (.inl h) h2
  mine _ _ _ _ _ _ h := h.elim
  sub _ _ _ h := h.elim
  slot _ _ _ h := h.elim
  frame c bs d d' _ h hag := ⟨h.1, fun q hq ↦ (hag q (.inl ⟨.inr hq, id⟩)).trans (h.2 q hq)⟩
  blocks _ _ _ _ := rfl
  keep _ _ _ _ _ _ := trivial
  init _ _ := ⟨rfl, trivial⟩

/-- **On a buffer of zeros the claims of a tiling leave the model's sums.** -/
theorem sums_end [Kraken.Labels] (hinv : Inv y e0) (h9 : 24 * y.N + 8 ≤ 2 ^ 64) (hz : ∀ q, InRange y.buf (24 * y.N) q → e0.get? q = some 0) {cs : List Claim} {bs : Claim → List (BitVec 64 × Nat)} (ht : Tiles T 0 y.tasks cs)
    (hQ : ∀ c ∈ cs, sumsQ y e0 c (bs c) d) : y.sums.size = y.N ∧ ∀ x < y.N, F192At (fun _ ↦ True) d (y.elA x) (y.sums.getD x 0) := by
  have hT := sums_regions hinv.bufN h9
  have hT2 : TaskRegions y.task y.reg y.tasks _ := hT.ranges y.ranges y.tasks
  refine y.sums_at hT hinv.env.gs hinv.env.nLog9 hinv.env.n_pos hz fun p hp ↦ ?_
  obtain ⟨x, hx, o, ho, rfl⟩ := y.buf_el hp
  obtain ⟨t, ht1, h1, h2⟩ := y.covered hinv.env.nLog9 hinv.env.n_pos hx
  obtain ⟨c, hc, h3, h4⟩ := OpenFolds.tiles_cover ht (Nat.zero_le t) ht1
  have hr : regionAt y.reg y.tasks t (y.elA x + BitVec.ofNat 64 o) := ⟨ht1, x, h1, h2, hx, y.elReg_of_lt ho⟩
  rw [(hQ c hc).2 _ ⟨t, h3, h4, hr⟩]
  show (loopEff (fun t ↦ taskAt y.task y.tasks t) c e0).get? _ = _
  rw [TaskRegions.tasksRun_eq, loopEff, hT2.foldl_get?_of_mem _ _ _ hr, hT2.foldl_get?_of_mem _ _ _ hr, ite_eq_left ⟨h3, by omega⟩, ite_eq_left ⟨Nat.zero_le t, by omega⟩]

variable [Host] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {cell : BitVec 64} {stop : MachineState → Prop}

/-- **Each claim's confined walk**, from a memory `e` with the job's bytes of `e0`. -/
theorem sums_claims (hrun : ClaimRunIn rt S T (job y) cell (Inv y) (Bytes y) y.eff (regionsW y.reg y.tasks) (fun _ ↦ RdG y) stop) (hinv : Inv y e0) (h9 : 24 * y.N + 8 ≤ 2 ^ 64) (he : ∀ q, Bytes y q → e.get? q = e0.get? q) :
    ClaimRunSlots rt S T tbs False (job y) cell (Bytes y) Slots.none (fun _ ↦ Reads y) (regionsW y.reg y.tasks) (sumsQ y e0) (fun _ ↦ 0) stop e := by
  intro c hc m ks hp hg _ hJm _ hag _ _
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -, -, p10⟩ := hp
  have hag0 : ∀ q, Reads y q ∨ regionsW y.reg y.tasks c q → m.dmem.get? q = e0.get? q := fun q hq ↦ (hag q ⟨hq, id⟩).trans (he q (hq.imp_right y.regionsW_buf))
  have hInv : Inv y m.dmem := ⟨hinv.env.congr fun q hq ↦ hag0 q (.inl hq), hJm, hinv.bufN, hinv.sep⟩
  have h := run_kept (hrun c hc m ⟨p1, p2, p3, p4, p5, p6, p7, hInv, trivial, p10⟩ hg)
  have hR : ∀ q, RdG y q ∨ regionsW y.reg y.tasks c q ∨ scratchRet m S q → AllocRd S (RdNum False (tbs c.worker) (Reads y)) (regionsW y.reg y.tasks c) m [] q := fun q hq ↦ by
    rcases hq with (hq | hq) | hq | hq
    · exact .inl (.inl hq)
    · exact .inr (.inr (.inr (.inl ⟨"memset", by simp [runtimeSyms], by decide, hq⟩)))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
  show AllocGo _ _ _ _ _ _ _ _ _ 0 [] _
  rw [AllocGo, Slots.wr_none]
  refine (h.of_imp fun _ _ h ↦ runStepIn_mono hR (fun q hq ↦ hq.elim .inl fun h ↦ .inr (.inl h)) h).monoR fun st ⟨h1, h2, h3⟩ ↦ ?_
  rcases h1 with ⟨e1, e2, e3, e4, e5⟩ | h1
  · refine .inr ⟨⟨fun q hq ↦ h2 q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inl h)), h3⟩, e1, e2, e4.1, e5, ?_, fun _ h ↦ h⟩
    rw [Slots.done_none]
    refine ⟨rfl, fun q hq ↦ (e3 q fun hs ↦ p6 q (LibcWitness.scratch_scratchRet hs) (.inr (y.regionsW_buf hq))).trans ?_⟩
    exact (regions_confined ((sums_regions hinv.bufN h9).ranges y.ranges y.tasks)).2.1 c m.dmem e0 (fun p hp ↦ hag0 p (.inr (hp.resolve_left id))) q hq
  · exact .inl h1

end

#guard_axioms sums_claims
#guard_axioms sums_use
#guard_axioms sums_end

end ProverX64V3Clmul.KeccakGkr.StepSums
