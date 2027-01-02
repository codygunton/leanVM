module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Entry
public import ProverX64V3Clmul.KeccakGkr.StepSums.Steps5
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Statement8
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Statement16
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Statement32
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Statement64
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Contract.Commit.Room
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `step_sums`' sums trampoline: a claim's confined walk

`claimRun`: the trampoline of either instance, on a claim of the job, is a `ClaimRunIn`: it adds to the claim's elements their groups' folds
(`Layout.eff`), reads only the job's bytes and `memset`'s GOT slot (`RdG`), writes only the claim's elements, and stops only as `fold_group` does
(a slot outside `committed`). It takes `fold_group`'s four instances from their proofs, and `memset` as the runtime's.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift MemsetR FoldGroupSpecR PlacedN)

@[expose] public section

variable [Host]

/-- **The job's invariant**: the memory that the job reads, its bytes mapped, the buffer apart from what the job reads. -/
structure Inv (y : Layout) (d : DataMem) : Prop where
  env : JobEnv y d
  mapped : ∀ q, Bytes y q → (d.get? q).isSome
  bufN : NoWrap y.buf (24 * y.N)
  sep : ∀ q, InRange y.buf (24 * y.N) q → ¬ RdG y q

/-- The four instances of `fold_group`, placed in the host. -/
def FoldsPlaced : Prop := ∀ N ∈ FoldGroup.chunkCounts, ∃ k, PlacedN N k

/-- The trampoline's stack: its frame, `fold_group`'s largest and the runtime's. -/
def stackRoom (L : Lay) (budget S : Nat) : Prop := fsz L + (FoldGroup.frame 64 + budget) ≤ S

end

public section

variable [Host]

/-- Every step of the code within `Rd` and `Wr` is one of a claim's segment. -/
theorem liftIn (rt : Runtime) (Rd Wr : BitVec 64 → Prop) : Lift (RunStepIn Host.exe rt.loose Rd Wr) Rd Wr :=
  fun _ P h ↦ .step _ P (.inl (step1Acc_iff.mp h)) fun _ h ↦ .done _ h

/-- `memset` in a claim's segment. -/
theorem memsetIn (rt : Runtime) (Rd Wr : BitVec 64 → Prop) {S : Nat} (hS : rt.budget ≤ S) : MemsetR (RunStepIn Host.exe rt.loose Rd Wr) Rd Wr S := by
  rintro m ⟨⟨hpre, hst, hdf⟩, hstk, hdst⟩
  refine .step _ (RetOf (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false) m) (.inr (.inr (.inr (.inl ⟨S, hS, rfl, hpre, hst, .loose hdf,
    fun q hq ↦ (hstk q hq).1, fun q hq ↦ hq.elim (hdst q) fun hq ↦ (hstk q (LibcWitness.scratch_scratchRet hq)).2, fun _ h ↦ h⟩)))) fun st h ↦ .done _ h

/-- `fold_group`'s instances in a claim's segment. -/
theorem foldsIn (hF : FoldsPlaced) (rt : Runtime) (Rd Wr : BitVec 64 → Prop) {S : Nat} (hS : FoldGroup.frame 64 + rt.budget ≤ S) :
    ∀ N ∈ FoldGroup.chunkCounts, FoldGroupSpecR (RunStepIn Host.exe rt.loose Rd Wr) Rd Wr N S := by
  intro N hN
  obtain ⟨k, hp⟩ := hF N hN
  have hm := memsetIn rt Rd Wr (Nat.le_refl rt.budget)
  have hf : ∀ M, FoldGroup.frame M ≤ FoldGroup.frame 64 → FoldGroup.frame M + rt.budget ≤ S := fun M h ↦ by omega
  simp only [FoldGroup.chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl
  · exact FoldGroup.foldGroupSpecR8 hp (hf 8 (by decide)) hm
  · exact FoldGroup.foldGroupSpecR16 hp (hf 16 (by decide)) hm
  · exact FoldGroup.foldGroupSpecR32 hp (hf 32 (by decide)) hm
  · exact FoldGroup.foldGroupSpecR64 hp (hf 64 (by decide)) hm

variable {L : Lay} {x : Ctx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {code : List Directive} (C : TrampCode L code)

include C

/-- A group's blocks. -/
theorem blocks (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) (hF : ∀ N ∈ FoldGroup.chunkCounts, FoldGroupSpecR tr x.Rd x.Wr N x.Sf)
    {t G : Nat} : ∀ (n b : Nat), b + n = 8 → 0 < n → ∀ (g : Nat → BitVec 64) (st : MachineState),
      At2 k x.m0 (fsz L) (x.Out L) noH (c115 L) (P115 x t G b) g st → Eventually tr (fun st' ↦
        (G + 1 < x.y.gs.length ∧ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c98 L) (P98 x t (G + 1)) g' st') ∨
          ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c15 L) (P15 x t) g' st') st
  | 0, _, _, h0, _, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | n + 1, b, hb, _, g, st, hA => by
    refine Eventually.bindR (s115 C hp h hl hF hA) fun st1 ⟨g1, h1⟩ ↦ Eventually.bindR (s164 C hp h hl h1) fun st2 ⟨g2, h2⟩ ↦
      Eventually.bindR (s170 C hp h hl h2) fun st3 h3 ↦ ?_
    rcases h3 with ⟨h7, g3, h3⟩ | h3
    · exact blocks hp h hl hF n (b + 1) (by omega) (by omega) g3 st3 h3
    · exact .done _ h3

/-- A task's groups. -/
theorem groups (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) (hF : ∀ N ∈ FoldGroup.chunkCounts, FoldGroupSpecR tr x.Rd x.Wr N x.Sf)
    {t : Nat} : ∀ (n G : Nat), x.y.gs.length - G ≤ n → ∀ (g : Nat → BitVec 64) (st : MachineState),
      At2 k x.m0 (fsz L) (x.Out L) noH (c98 L) (P98 x t G) g st → Eventually tr (fun st' ↦
        ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c15 L) (P15 x t) g' st') st
  | 0, G, hn, g, st, hA => by have := hA.p.1.hG; omega
  | n + 1, G, hn, g, st, hA => by
    refine Eventually.bindR (s98 C hp h hl hA) fun st1 ⟨g1, h1⟩ ↦ Eventually.bindR (blocks C hp h hl hF 8 0 rfl (by decide) g1 st1 h1) fun st2 h2 ↦ ?_
    rcases h2 with ⟨hG, g2, h2⟩ | h2
    · exact groups hp h hl hF n (G + 1) (by omega) g2 st2 h2
    · exact .done _ h2

/-- The claim's tasks. -/
theorem tasks (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) (hF : ∀ N ∈ FoldGroup.chunkCounts, FoldGroupSpecR tr x.Rd x.Wr N x.Sf)
    (hms : MemsetR tr x.Rd x.Wr x.Sf) : ∀ (n t : Nat), x.c.stop - t ≤ n → ∀ (g : Nat → BitVec 64) (st : MachineState),
      At2 k x.m0 (fsz L) (x.Out L) noH (c21 L) (P21 x t) g st → Eventually tr (fun st' ↦
        ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c192 L) (P192 x) g' st') st
  | 0, t, hn, g, st, hA => by have := hA.p.1.t2; omega
  | n + 1, t, hn, g, st, hA => by
    have next : ∀ g1 st1, At2 k x.m0 (fsz L) (x.Out L) noH (c15 L) (P15 x t) g1 st1 → Eventually tr (fun st' ↦
        ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c192 L) (P192 x) g' st') st1 := fun g1 st1 h1 ↦ by
      refine Eventually.bindR (s15 C hp h hl h1) fun st2 h2 ↦ ?_
      rcases h2 with h2 | ⟨ht, g2, h2⟩
      · exact .done _ h2
      · exact tasks hp h hl hF hms n (t + 1) (by omega) g2 st2 h2
    refine Eventually.bindR (s21 C hp h hl hA) fun st1 ⟨g1, h1⟩ ↦ Eventually.bindR (s41 C hp h hl hms h1) fun st2 ⟨g2, h2⟩ ↦
      Eventually.bindR (s69 C hp h hl h2) fun st3 h3 ↦ ?_
    rcases h3 with ⟨g3, h3⟩ | ⟨-, g3, h3⟩
    · exact next g3 st3 h3
    · exact Eventually.bindR (groups C hp h hl hF _ 0 (Nat.le_refl _) g3 st3 h3) fun st4 ⟨g4, h4⟩ ↦ next g4 st4 h4

/-- **The trampoline from its entry**, under any step relation that takes its confined steps: it returns with the claim's effect. -/
theorem trampoline (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) (hF : ∀ N ∈ FoldGroup.chunkCounts, FoldGroupSpecR tr x.Rd x.Wr N x.Sf)
    (hms : MemsetR tr x.Rd x.Wr x.Sf) : Eventually tr
      (RetOf (fun m m' ↦ SameOutside (x.y.eff x.c m.dmem) m'.dmem (scratch m x.S) ∧ Saved m m' ∧ m'.df = false) x.m0)
        ⟨x.m0, Host.addrOf k⟩ := by
  refine Eventually.bindR (sE (x := x) C hp h hl) fun st1 ⟨g1, h1⟩ ↦
    Eventually.bindR (tasks C hp h hl hF hms _ _ (Nat.le_refl _) g1 st1 h1) fun st2 ⟨g2, h2⟩ ↦ ?_
  refine Eventually.monoR (s192 C hp h hl h2) fun st3 ⟨e1, e2, e3, e4, e5, e6⟩ ↦ ⟨e1, e2, fun q hq ↦ ?_, e3, e4⟩
  -- the buffer is the claim's effect; the rest is as at the entry
  have hcell : ∀ i < 8, ¬ InRange x.y.buf (24 * x.y.N) (rspOf x.m0 + BitVec.ofNat 64 i) := fun i hi hb ↦
    (h.off _ ((h.scrR _).2 (by
      have hr := h.rsp
      rw [toNat_off (n := 8) (by unfold NoWrap; exact hr.2) hi]; omega))).2 hb
  have hTR := x.y.el_taskRegions h.bufN hcell
  by_cases hb : x.Buf q
  · exact x.y.bufAt_end hTR h.env.nLog9 h.env.n_pos h.bufM e6 hb
  · refine (e5 q fun hn ↦ hn.elim hq hb).trans ?_
    exact ((regions_confined (x.y.taskRegions h.bufN hcell x.y.tasks)).1 x.c x.m0.dmem q fun hw ↦ hb (x.y.regionsW_buf hw)).symm

omit C in
/-- What a claim finds at the trampoline's entry. -/
theorem okOf (hL : L = L1 ∨ L = L2) {y : Layout} (hK : y.K = L.K) {S Sf : Nat} (hS : fsz L + Sf ≤ S) {c : Claim} (hc0 : c.start < c.stop)
    (hcn : c.stop ≤ y.tasks) {m : MachineData} (hrdi : reg m .rdi = y.e) (hrsi : (reg m .rsi).toNat = c.start) (hrdx : (reg m .rdx).toNat = c.stop)
    (hst : StackOk m S) (hJ : ∀ q, scratchRet m S q → ¬ Bytes y q) (hinv : Inv y m.dmem) (hdf : CallRule m) (hgot : GotSeen m S) :
    Ok L ⟨y, c, m, S, Sf⟩ := by
  have hms : ("memset" : Kraken.Label) ∈ runtimeSyms := by simp [runtimeSyms]
  have hG : ∀ q, scratchRet m S q → ¬ RdG y q := fun q hq hr ↦ hr.elim (fun hr ↦ hJ q hq (.inl hr)) fun hr ↦
    CallGot.not_apart ⟨"memset", by simp, hr⟩ (hgot.2 q hq)
  exact {
    hL, K := hK, st := hc0, le := hcn, rdi := hrdi, rsi := hrsi, rdx := hrdx, stk := hst, room := hS, df := hdf, env := hinv.env
    rdM := fun q hq ↦ hq.elim (fun hq ↦ hinv.mapped q (.inl hq)) fun hq ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact (hgot.1 _ hms).1.1 i hi
    bufM := fun i hi ↦ hinv.mapped _ (.inr (inRange_ofNat hi (by have := hinv.bufN; unfold NoWrap at this; omega)))
    bufN := hinv.bufN, sep := hinv.sep, off := fun q hq ↦ ⟨hG q hq, fun hb ↦ hJ q hq (.inr hb)⟩, got := (hgot.1 _ hms).1, gotN := (hgot.1 _ hms).2 }

/-- **A claim's confined walk through the trampoline**: it does not stop, so it meets the contract for any set of stops. -/
theorem claimRun (hp : Placed code k) (hL : L = L1 ∨ L = L2) (hF : FoldsPlaced) (rt : Runtime) {S T : Nat} (hS : stackRoom L rt.budget S)
    (y : Layout) (hK : y.K = L.K) (htr : code[0]? = some (.label y.tramp)) (cell : BitVec 64) {stop : MachineState → Prop} :
    ClaimRunIn rt S T (job y) cell (Inv y) (Bytes y) y.eff (regionsW y.reg y.tasks) (fun _ ↦ RdG y) stop := by
  intro c ⟨hc0, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, h16, hJ, _, hinv, _, hdf⟩ hgot
  let x : Ctx := ⟨y, c, m, S, FoldGroup.frame 64 + rt.budget⟩
  have hentry : (job y).entry = Host.addrOf (k + 0) := hp.label htr
  show Eventually (RunStepIn Host.exe rt.loose x.Rd x.Wr) _ (⟨m, (job y).entry⟩ : MachineState)
  rw [hentry, Nat.add_zero]
  exact (trampoline (x := x) C hp (okOf hL hK hS hc0 hcn hrdi hrsi hrdx hst hJ hinv (.of h16 hdf) hgot) (liftIn rt x.Rd x.Wr)
    (foldsIn hF rt x.Rd x.Wr (Nat.le_refl (FoldGroup.frame 64 + rt.budget)))
    (memsetIn rt x.Rd x.Wr (Nat.le_add_left rt.budget (FoldGroup.frame 64)))).monoR fun _ h ↦ .inl h

/-- **The trampoline called by the site itself**, on all the tasks: the machine's own steps, `memset` by its contract. It does not stop, so it
meets the contract for any set of stops `Stp`. -/
theorem inlineRunTo {rt : Runtime} (hp : Placed code k) (hL : L = L1 ∨ L = L2) (hF : FoldsPlaced) {S S' : Nat} (hms : MemsetSpec rt S') (hS : stackRoom L S' S)
    (y : Layout) (hK : y.K = L.K) (htr : code[0]? = some (.label y.tramp)) (Stp : MachineState → Prop) :
    ProverAsm.Contract.Commit.Room.SpecVia Stp (Kraken.label! y.tramp)
      (fun m ↦ reg m .rdi = y.e ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 y.tasks ∧ StackOk m S ∧
        (∀ q, scratchRet m S q → ¬ Bytes y q) ∧ Inv y m.dmem ∧ DataRule rt (fun q ↦ regionsW y.reg y.tasks ⟨0, y.tasks, 0⟩ q ∨ scratchRet m S q) m ∧ GotSeen m S)
      (fun m m' ↦ SameOutside (tasksRun y.task y.tasks m.dmem) m'.dmem (scratch m S) ∧ Saved m m' ∧ m'.df = false) := by
  intro m ⟨hrdi, hrsi, hrdx, hst, hJ, hinv, hdf, hgot⟩
  have hn := hinv.env.n_pos
  have h9 := hinv.env.nLog9
  have h64 := LibcWitness.WordAt.lt64 hinv.env.np
  have ht := y.tasks_eq h9 hn
  have ht0 : 0 < y.tasks := by
    have := Nat.le_of_dvd hn (y.dvd512 h9)
    rw [ht]; omega
  let c : Claim := ⟨0, y.tasks, 0⟩
  let x : Ctx := ⟨y, c, m, S, FoldGroup.frame 64 + S'⟩
  have h : Ok L x := okOf hL hK hS ht0 (Nat.le_refl _) hrdi (by rw [hrsi]; rfl) (by rw [hrdx, toNat_ofNat_of (by omega)]) hst hJ hinv hdf.1 hgot
  have hw : ∀ q, x.Wr q → ∀ b, ¬ rt.Fixes q b := fun q hq b hb ↦ (hdf.2 q b hb).2 hq
  have hentry : Kraken.label! y.tramp = Host.addrOf (k + 0) := hp.label htr
  rw [hentry, Nat.add_zero]
  have hf : ∀ M, FoldGroup.frame M ≤ FoldGroup.frame 64 → FoldGroup.frame M + S' ≤ FoldGroup.frame 64 + S' := fun M h ↦ by omega
  have hfold : ∀ N ∈ FoldGroup.chunkCounts, FoldGroupSpecR (ProverAsm.Runtime.X64.Conf.fix rt).tr x.Rd x.Wr N x.Sf := by
    intro N hN
    obtain ⟨j, hj⟩ := hF N hN
    simp only [FoldGroup.chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at hN
    rcases hN with rfl | rfl | rfl | rfl
    · exact FoldGroup.foldGroupSpecR8 hj (hf 8 (by decide)) (.of_spec hms hw)
    · exact FoldGroup.foldGroupSpecR16 hj (hf 16 (by decide)) (.of_spec hms hw)
    · exact FoldGroup.foldGroupSpecR32 hj (hf 32 (by decide)) (.of_spec hms hw)
    · exact FoldGroup.foldGroupSpecR64 hj (hf 64 (by decide)) (.of_spec hms hw)
  have hset : MemsetR (ProverAsm.Runtime.X64.Conf.fix rt).tr x.Rd x.Wr x.Sf := by
    rintro m1 ⟨⟨hpre, hst1, hdf1⟩, hstk, hdst⟩
    have hst1 : StackOk m1 (FoldGroup.frame 64 + S') := hst1
    have hs2 : StackOk m1 S' := by
      obtain ⟨q1, q2, q3⟩ := hst1
      refine ⟨by omega, q2, fun i hi ↦ ?_⟩
      obtain ⟨j, hj, e⟩ := addr_of_range (b := rspOf m1 - BitVec.ofNat 64 (FoldGroup.frame 64 + S')) (n := FoldGroup.frame 64 + S' + 8)
        (a := rspOf m1 - BitVec.ofNat 64 S' + BitVec.ofNat 64 i)
        (by rw [KeccakGkr.toNat_sub_of_le q1, toNat_off (n := S' + 8) (by unfold NoWrap; rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega) hi,
              KeccakGkr.toNat_sub_of_le (by omega)]; omega)
        (by rw [KeccakGkr.toNat_sub_of_le q1, toNat_off (n := S' + 8) (by unfold NoWrap; rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega) hi,
              KeccakGkr.toNat_sub_of_le (by omega)]; omega)
      rw [e]
      exact q3 j hj
    refine (MemsetR.of_spec (Rd := x.Rd) hms hw m1 ⟨⟨hpre, hs2, hdf1⟩, fun q hq ↦ hstk q (by
      show scratchRet m1 (FoldGroup.frame 64 + S') q
      rw [KeccakGkr.scratchRet_iff hs2.1 hs2.2.1] at hq
      rw [KeccakGkr.scratchRet_iff hst1.1 hst1.2.1]
      omega), hdst⟩).monoR fun st ⟨e1, e2, ⟨⟨d, hq, hsc⟩, hk⟩, e4⟩ ↦ ⟨e1, e2, ⟨⟨d, hq, fun q hq' ↦ hsc q fun hs ↦ hq' ?_⟩, hk⟩, e4⟩
    rw [KeccakGkr.scratch_iff hs2.1] at hs
    show scratch m1 (FoldGroup.frame 64 + S') q
    rw [KeccakGkr.scratch_iff hst1.1]
    omega
  refine Eventually.monoR (ProverAsm.Runtime.X64.Conf.fix_run (trampoline (x := x) C hp h (Lift.fix hw) hfold hset)
    fun p b hp ↦ ⟨(hdf.2 p b hp).1, fun h ↦ h⟩) fun st ⟨⟨e1, e2, e3, e4⟩, _⟩ ↦ .inl ⟨e1, e2, ?_, e4⟩
  have := regionsEff_whole y.task y.tasks 0 m.dmem
  rw [← this]
  exact e3

/-- `inlineRunTo` with each stop entry as a stop. -/
theorem inlineRun {rt : Runtime} (hp : Placed code k) (hL : L = L1 ∨ L = L2) (hF : FoldsPlaced) {S S' : Nat} (hms : MemsetSpec rt S') (hS : stackRoom L S' S)
    (y : Layout) (hK : y.K = L.K) (htr : code[0]? = some (.label y.tramp)) :
    SpecOrStop (Kraken.label! y.tramp) (fun m ↦ reg m .rdi = y.e ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 y.tasks ∧ StackOk m S ∧
        (∀ q, scratchRet m S q → ¬ Bytes y q) ∧ Inv y m.dmem ∧ DataRule rt (fun q ↦ regionsW y.reg y.tasks ⟨0, y.tasks, 0⟩ q ∨ scratchRet m S q) m ∧ GotSeen m S)
      (fun m m' ↦ SameOutside (tasksRun y.task y.tasks m.dmem) m'.dmem (scratch m S) ∧ Saved m m' ∧ m'.df = false) :=
  inlineRunTo C hp hL hF hms hS y hK htr AtStop

end

#guard_axioms claimRun
#guard_axioms inlineRunTo

end ProverX64V3Clmul.KeccakGkr.StepSums
