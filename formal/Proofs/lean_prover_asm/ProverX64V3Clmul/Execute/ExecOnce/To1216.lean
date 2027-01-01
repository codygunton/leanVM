module

public import ProverX64V3Clmul.Execute.ExecOnce.MarkRun
public import ProverX64V3Clmul.Execute.ExecOnce.MemRun
public import ProverX64V3Clmul.Execute.ExecOnce.EnvSteps
import ProverX64V3Clmul.Execute.ExecOnce.LoopNew
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the streams numbered (931) to the choice between `segments::run` and `walk` (1216)

- `blk1026`, `mem1026`: the blocks and the memory's facts that the plan keeps from 1026 on;
- `At1216`: the plan, the streams, the `Mem` with the public input, the counts, the flag `segments`;
- `to_1216`: the marks (`marks_1026`), the memory (`mem_run`) and the lookup (`env_run`) in one, or an allocation
  failure.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (noMark)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr GPowNewAllocSpec gpowNewFrame)
open LeanVM.Parameters (E)

@[expose] public section

/-- The streams', the ids', the lists' and the dispatch's other blocks. -/
def blk1026 (x : PCx) (H : StrHdr) (lp : BitVec 64) (L : Nat) (E' : List Region) : List Region :=
  H.s.block 40 ++ (hsBlk x.K x.hp ++ (lsBlk L lp ++ E'))

/-- What they hold. -/
def mem1026 [Kraken.Labels] (c : Call) (x : PCx) (H : StrHdr) (ss : List StrE) (ps hsv : List Nat) (lp : BitVec 64)
    (L : Nat) (lq : Nat → BitVec 64) (ln fs : Nat → Nat) (G : DataMem → Prop) : DataMem → Prop :=
  MarkedM (KeptM c x H ss hsv G) (markP x H ss ps hsv lp L ln fs) lq L

/-- **At 1216**, `nc` instructions, the main frame `mf`, the public input `v0`, `v1`, the flag `seg` (ghost 175); the
counts at ghost 168, not null and 4-byte aligned. -/
def At1216 [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 : Nat → BitVec 64) (x : PCx) (lp : BitVec 64)
    (L : Nat) (lq : Nat → BitVec 64) (ln fs : Nat → Nat) (E' : List Region) (G : DataMem → Prop) (mf nc : Nat)
    (v0 v1 : E) (seg : Bool) (st : MachineState) : Prop :=
  ∃ (H : StrHdr) (ss : List StrE) (ps : List Nat) (tm : String → Option Nat) (hsv : List Nat) (g : Nat → BitVec 64)
    (h : GPowHdr) (pt : VecHdr) (pg : Nat → BitVec 64),
    StrOk c H ss ps tm ∧ PSt c x x.T H ss ps hsv ∧ hsv.length = x.K ∧ StrG H ss.length g ∧ HsG x x.T hsv.length g ∧
    HeldM c (hsBlk nc (g 168) ++ blk1026 x H lp L E')
      (CntM (fun d ↦ mem1026 c x H ss ps hsv lp L lq ln fs G d ∧ HintB d) (g 168) nc) ∧
    (g 175).toNat = seg.toNat ∧ (g 168 ≠ 0 ∧ (g 168).toNat % 4 = 0) ∧
    AtD k c D c1216 (PMem c g0 (hsBlk nc (g 168) ++ blk1026 x H lp L E')
      (CntM (fun d ↦ mem1026 c x H ss ps hsv lp L lq ln fs G d ∧ HintB d) (g 168) nc) (max (nc + 2) mf) h pt pg
      ((max mf 2 - 1) / 65536 + 1) (max mf 2) (pubCells v0 v1)) g st

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g0 : Nat → BitVec 64} {x : PCx} {E0 E' : List Region}
  {F G : DataMem → Prop} {lp : BitVec 64} {L : Nat} {lq : Nat → BitVec 64} {ln fs : Nat → Nat} {st : MachineState}

/-- **From 931 to 1216**, or an allocation failure. `hlive`: no live block of the entry meets the frame; `h30`, `h31`,
`h34`, `h36`, `h45`:
the dispatch's ghosts (the main frame, the instructions, the lists' buffer, the cells, the lists' number). -/
theorem to_1216 (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hro : LoopRo c) (hfree : FreeSpec c.rt c.S)
    {Sg Sm : Nat} (hSg : Sg + gpowNewFrame = c.S) (hSm : Sm + Grow.growFrame = c.S)
    (hnew : GPowNewAllocSpec c.rt Sg) (hcpy : MemcpySpec c.rt c.S) (hgrow : Grow.GrowHoleAbortSpec c.rt Sm)
    (hcal : CallocSpec c.rt c.S) (henv : EnvLookupP c)
    (hlive : ∀ b ∈ c.σ.live, Apart b.1 b.2 c.fr.base (frameSize + 8)) (hhint : HintRo c (· = c.m0.dmem))
    (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i)) {seg : Bool} (hs : SegArg c seg)
    (hG0 : x.G0 = fun d ↦ SrcAt c d ∧ F d)
    (hids : ∀ q < x.T, ∀ s ∈ (x.part q).2.1, s = noMark ∨ s < (x.part q).1.length)
    (hlen : ((List.range x.T).map fun q ↦ (x.part q).2.1.length).sum = x.K) (hK : 4 * x.K < 2 ^ 64)
    (hL : ListsH c E0 F lp L lq ln fs E' G) (hroom : ∀ l < L, fs l + ln l ≤ x.K) (h34 : g0 34 = lp)
    (h45 : g0 45 = BitVec.ofNat 64 L) {mf nc : Nat} (h30 : g0 30 = BitVec.ofNat 64 mf)
    (h31 : g0 31 = BitVec.ofNat 64 nc) (h36 : g0 36 = BitVec.ofNat 64 (max mf 2)) (hmf : mf < 2 ^ 32)
    (hnc : 4 * (nc + 2) < 2 ^ 64) (hu : max (nc + 2) mf < ProverAsm.Model.Hints.maxIndex) {v0 v1 : E}
    (hv0 : PubAt c v0 0) (hv1 : PubAt c v1 24) (h : At931 k c D g0 x E0 st) :
    Eventually (step1 Host.exe) (fun st' ↦
      At1216 k c D g0 x lp L lq ln fs E' G mf nc v0 v1 seg st' ∨ AllocAbort st') st := by
  refine (marks_1026 hp he hl hro hfree hG0 hids hlen hK hL hroom h34 h45 h).bind fun s1 h1 ↦ ?_
  obtain ⟨H, ss, ps, tm, hsv, g1, a1, a2, a3, a4, a5, a6, hM, hA1⟩ := h1
  have hP : PAft c g0 (blk1026 x H lp L E') (mem1026 c x H ss ps hsv lp L lq ln fs G) g1 s1.data := hA1.p
  refine (mem_run hp he hl hSg hSm hnew hcpy hgrow hcal hlive hhint hD hM a6 ((hP.ghosts 30 (by decide)).trans h30)
    ((hP.ghosts 31 (by decide)).trans h31) ((hP.ghosts 36 (by decide)).trans h36) hmf hnc hu hv0 hv1 hA1).bind
    fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨g2, h, pt, pg, k2, hA2, hal⟩
  · exact .done _ (.inr h2)
  have hM2 : HeldM c (hsBlk nc (g2 168) ++ blk1026 x H lp L E')
      (CntM (fun d ↦ mem1026 c x H ss ps hsv lp L lq ln fs G d ∧ HintB d) (g2 168) nc) :=
    cntM_held fun d d' hs hd ↦ ⟨hM d d' hs hd.1, hintB_held hhint d d' hs hd.2⟩
  refine (env_run hp he hl henv hs hD hM2 hA2).mono fun s3 ⟨g3, k3, f3, hA3⟩ ↦ .inl ?_
  have hk : ∀ j < 163, g3 j = g1 j := fun j hj ↦ (k3 j (by omega)).trans (k2 j hj)
  have e : g2 168 = g3 168 := (k3 168 (by decide)).symm
  rw [e] at hM2 hA3
  exact ⟨H, ss, ps, tm, hsv, g3, h, pt, pg, a1, a2, a3, a4.of fun i _ _ ↦ hk i (by omega),
    a5.of ((hk 67 (by decide)).trans a5.g67) fun j _ _ _ _ ↦ hk j (by omega), hM2, f3, by rwa [k3 168 (by decide)], hA3⟩

#guard_axioms to_1216

end

end ProverX64V3Clmul.Execute.ExecOnce
