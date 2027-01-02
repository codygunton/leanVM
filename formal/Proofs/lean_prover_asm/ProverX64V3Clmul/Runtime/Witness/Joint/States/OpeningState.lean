import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpeningRegions
import ProverAsm.Heavy

/-!
# The state at the call of `pcs::open`, with two threads

`Now`: the process of `BodyState.lean` with the bytes of `OpeningBytes.lean`. Here are the call's arguments (`argsO`), what the bytes hold, what `prove_execution` holds (`Now.late`), and the regions and blocks of the call.
-/

namespace ProverAsm.Witness.OpeningCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.Bus (transcriptRun)
open ProverAsm.Statement.Bus.X64 (PsPre)
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut ProverAsm.Witness.ReductionCut
open ProverAsm.Statement.Whir (StackPoint StackClaimsAt pointOf ringBlock)
open ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Witness.TwoState.OpenTwo (arrayL array_mem array_label array_other apart_array openTables_mem pcsTables_mem jobTables_mem jumps_mem callee_slots open_slots grind_slot once_slot index_mem queries_mem queries_label pcsRo_sub read_open)
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The state -/

/-- The claims' points, by their number. -/
theorem zip_points {n : Nat} {cs : List ClaimDesc} (h : n = cs.length) (f : ClaimDesc → Nat) : ((List.zip ((List.range n).map sP) cs).map fun pc ↦ (pc.1, 24 * f pc.2)) = (List.range cs.length).map fun i ↦ (sP i, 24 * f (cs.getD i default)) := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i < cs.length := by simpa using h2
  simp [List.getElem?_eq_getElem hi]

/-- The registers of the call, with `n` claims; RBP has the capacity of the output claim's first buffer, R12 the sign of an absent `Vec`. -/
def regsO' (n : Nat) : Reg64s := { rbp := 42, r12 := 0x8000000000000000, rsp := 0x3FE488, rdi := 0x3FE850, rsi := 0x3FE9D0, rdx := 0x3FE760, rcx := 0x11684ed0, r8 := ⟨BitVec.ofNat 64 n⟩, r9 := 0x3FE7E0 }

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 sp5 : Sponge} {bytes b3 : List UInt8} {ret : Nat} {g : Nat → UInt64} {op : ProverAsm.Model.KeccakGkr.Opening}

/-- The bytes. -/
abbrev restP (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp5 : Sponge) (pf : List UInt8) (ret : Nat) (g : Nat → UInt64) (op : ProverAsm.Model.KeccakGkr.Opening) : List Ent :=
  restV W z ps sp q s xi chi r o sp5 pf ret g op ++ callP z op (ringBlock W.layout.stackLog W.layout)

/-- **The state**, on the values of a run over the Keccak reduction. -/
structure Now (G C : Label → Nat) (σ : RtState) (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp4 : Sponge)
    (bytes : List UInt8) (ret : Nat) (g : Nat → UInt64) (op : ProverAsm.Model.KeccakGkr.Opening) (sp5 : Sponge) (b3 : List UInt8) : Prop where
  vals : RVals W z ps sp q s xi chi r o sp4 bytes
  run : transcriptRun (keccakScript W o) sp4 = some (op, sp5, b3)
  len : b3.length = redN
  point : op.point.length = 15
  slices : op.slices.length = 64
  good : Good sp5
  proc : Proc G C σ d W sizesP ownP (restP W z ps sp q s xi chi r o sp5 (ps.proof ++ (bytes ++ b3)) ret g op)

/-- The memory. -/
abbrev dmP (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (bytes : List UInt8) (ret : Nat) (g : Nat → UInt64)
    (op : ProverAsm.Model.KeccakGkr.Opening) (sp5 : Sponge) (b3 : List UInt8) : DataMem := dmB d W (restP W z ps sp q s xi chi r o sp5 (ps.proof ++ (bytes ++ b3)) ret g op)

/-- The claims. -/
abbrev claimsP (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (s : BusState) (xi : E) (chi : List E) (r : E) : List ClaimDesc := openingClaims sInput (lateV W z ps sp s xi chi) r

/-- Their number. -/
abbrev nP (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (s : BusState) (xi : E) (chi : List E) (r : E) : Nat := (claimsP W z ps sp s xi chi r).length

/-- **The arguments.** -/
def argsO (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (op : ProverAsm.Model.KeccakGkr.Opening) (sp5 : Sponge) (pf : List UInt8) : PcsOpenArgs where
  ps := fA 960
  sponge := sp5
  proof := pf
  openings := []
  psBufs := ⟨(aPf, 0x100000), (8, 0), []⟩
  committed := fA 1344
  dataBufs := ⟨aEv, aTb, aNodes⟩
  μ := W.layout.stackLog
  ρ := sInput.rho
  zBuf := aZ
  z := z.1
  v := z.2
  stackVec := fA 720
  stackBuf := aQ
  stack := q
  claims := aS
  claimPtrs := (List.range (openP W z ps sp s xi chi r).length).map sP
  rest := claimsP W z ps sp s xi chi r
  ring := fA 848
  ringBufs := ⟨aRc, aOp, aSl⟩
  layout := W.layout
  point := op.point
  slices := op.slices
  owned := takenP

variable (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret g op sp5 b3)
include P

local notation "dP" => dmP d W z ps sp q s xi chi r o bytes ret g op sp5 b3
local notation "mP" => mB (regsO' (nP W z ps sp s xi chi r)) (dmP d W z ps sp q s xi chi r o bytes ret g op sp5 b3)
local notation "aP" => argsO W z ps sp q s xi chi r op sp5 (ps.proof ++ (bytes ++ b3))

/-! ### The bytes -/

theorem Now.holdsU {e : Ent} (he : e ∈ restU W z ps q (argsE W ps sp) s xi ret sp5 (ps.proof ++ (bytes ++ b3)) (openP W z ps sp s xi chi r) o) : HoldsAt dP e.1 e.2.2 :=
  P.proc.holds (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))

theorem Now.inMem : InMem dP W z ps q := fun _ he ↦ P.proc.now.holds ((List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))))

theorem Now.inCall : ∀ e ∈ callE ret sp5 (ps.proof ++ (bytes ++ b3)), HoldsAt dP e.1 e.2.2 := fun _ he ↦ P.holdsU (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he))))

theorem Now.inNew : ∀ e ∈ newE (openP W z ps sp s xi chi r) o, HoldsAt dP e.1 e.2.2 := fun _ he ↦ P.holdsU (List.mem_append_right _ he)

theorem Now.inOp : ∀ e ∈ opE op, HoldsAt dP e.1 e.2.2 := fun _ he ↦ P.proc.holds (List.mem_append_left _ (List.mem_append_right _ he))

theorem Now.inP : ∀ e ∈ callP z op (ringBlock W.layout.stackLog W.layout), HoldsAt dP e.1 e.2.2 := fun _ he ↦ P.proc.holds (List.mem_append_right _ he)

theorem Now.inCopy : ∀ e ∈ copyE z, HoldsAt dP e.1 e.2.2 := fun _ he ↦ P.inP _ (List.mem_append_left _ he)

theorem Now.le : (ps.proof ++ (bytes ++ b3)).length ≤ 0x100000 := by
  rw [← List.append_assoc]
  exact proof_le3 P.vals P.len

omit [Host] [End] P in
theorem ownK_P {b : BitVec 64 × Nat} (h : b ∈ ownK) : b ∈ ownP := List.mem_append_left _ (List.mem_append_left _ h)

omit [Host] [End] P in
theorem takP_P {b : BitVec 64 × Nat} (h : b ∈ takP) : b ∈ ownP := ownK_P (ownT_K ((ownT_iff _).2 (.inl (List.mem_append_left _ (List.mem_append_right _ (cols_ok.2.2.2 b h).1)))))

/-! ### What `prove_execution` holds -/

theorem Now.psPre : PsPre (held σ) (fA 960) (psT sp5 (ps.proof ++ (bytes ++ b3))) dP :=
  ps_in P.inMem (cap := 0x100000#64) (p := aPf) (fun _ he ↦ P.inCall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))) (pad_at (P.inCall (aPf, 0x100000, _) (List.mem_cons_of_mem _ List.mem_cons_self))) P.good.2 P.good.1
    ⟨P.le, by decide, by decide, by decide⟩ (P.proc.live.2 (.inl (ownK_P aPf_K))) (P.proc.mapped (by decide)) (P.proc.now.file.table _ ProverAsm.Witness.TwoState.rc_table).1

theorem Now.late : LateHeld sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (lateV W z ps sp s xi chi) (held σ) 2 pE wE (scW C) ownP aQ q ⟨aEv, aTb, aNodes⟩ aZ sp5 (bytes ++ b3) 8 mP where
  kept := P.proc.kept (by show (0x3FE488#64 : BitVec 64) = _; decide)
  transcript := by
    refine ⟨(psT sp5 (ps.proof ++ (bytes ++ b3))).heap, P.good.1, ⟨0x100000#64, aPf⟩, by rw [xf_eq]; exact P.psPre.1, fun b hb ↦ ?_⟩
    obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hb)
    exact ownK_P aPf_K
  commitment := commitment_at P.inMem P.vals.base (P.proc.mapped (by decide +kernel)) rfl fun _ hb ↦ takP_P hb

/-! ### The blocks of the call -/

theorem Now.low : LowStack.At G C (sC - 2944) σ d sizesP (progE W ++ restP W z ps sp q s xi chi r o sp5 (ps.proof ++ (bytes ++ b3)) ret g op) (mgC dP) mP := ⟨P.proc.now, rfl, rfl, by decide⟩

/-- A held block, or a part of one. -/
theorem Now.outOwn {b x : BitVec 64 × Nat} (hb : b ∈ ownP) (h0 : 0 < x.2) (h1 : x.1 = b.1) (h2 : x.2 ≤ b.2) : LowStack.Out sizesP x :=
  ⟨⟨b, ⟨P.proc.parts.pos _ hb, .inr ((P.proc.parts.blocks _).2 hb)⟩, by rw [h1], by rw [h1]; omega⟩, h0, .inr (by have := P.proc.parts.at' _ hb; rw [h1]; omega)⟩

omit [Host] [End] P in
theorem outFr {x : BitVec 64 × Nat} (h0 : 0 < x.2 ∧ 0x3FE490 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ 0x400000) : LowStack.Out sizesP x := ⟨⟨x, ⟨h0.1, .inl (by omega)⟩, Nat.le_refl _, Nat.le_refl _⟩, h0.1, .inr h0.2.1⟩

theorem Now.regs_eq : (aP).regions ++ (aP).owned ++ [(aP).oodBlock dP] ++ (aP).psBufs.blocks = regR (claimsP W z ps sp s xi chi r).length fun i ↦ (pointOf W.layout.stackLog ((claimsP W z ps sp s xi chi r).getD i default)).lowPoint.length := by
  have e0 : (aP).oodBlock dP = (aZ, 384) := by
    have h : wordOf dP (fA 1512) 8 = 16 := (ProverAsm.Bus.X64.wordAt_of_usizeAt (wordC P.inCopy (o := 1512) (v := 16) (by decide))).2
    refine Prod.ext rfl ?_
    show 24 * wordOf dP (off (fA 1344) 168) 8 = 384
    rw [fo]
    exact congrArg (24 * ·) h
  have e1 : (aP).psBufs.blocks = [(aPf, 0x100000)] := by
    show List.filter _ _ = _
    rfl
  have hn : (openP W z ps sp s xi chi r).length = (claimsP W z ps sp s xi chi r).length := List.length_map _
  have e2 : ((List.zip (aP).claimPtrs (aP).rest).map fun pc ↦ (pc.1, 24 * (pointOf (aP).μ pc.2).lowPoint.length)) =
      (List.range (claimsP W z ps sp s xi chi r).length).map fun i ↦ (sP i, 24 * (pointOf W.layout.stackLog ((claimsP W z ps sp s xi chi r).getD i default)).lowPoint.length) := zip_points hn fun c ↦ (pointOf W.layout.stackLog c).lowPoint.length
  rw [e0, e1]
  unfold PcsOpenArgs.regions
  rw [e2]
  unfold regR
  show [(fA 960, 288), (fA 1344, 240), (fA 720, 24), (aS, 56 * (claimsP W z ps sp s xi chi r).length), (fA 848, 32), (aRc, 48), (aOp, 24 * op.point.length), (aSl, 24 * op.slices.length)] ++ _ ++ takenP ++ _ ++ _ = _
  rw [P.point, P.slices]

/-- Each region is an argument off the callee's stack. -/
theorem Now.out_all : ∀ x ∈ regR (claimsP W z ps sp s xi chi r).length fun i ↦ (pointOf W.layout.stackLog ((claimsP W z ps sp s xi chi r).getD i default)).lowPoint.length, LowStack.Out sizesP x := by
  have hn : (claimsP W z ps sp s xi chi r).length ≤ 212 := by rw [show (claimsP W z ps sp s xi chi r).length = (openP W z ps sp s xi chi r).length from (List.length_map _).symm]; exact open_few
  have n0 : ∀ b ∈ newO, b ∈ ownP := fun _ h ↦ ownK_P (List.mem_append_left _ (List.mem_append_right _ h))
  have nv : ∀ b ∈ newV, b ∈ ownP := fun _ h ↦ List.mem_append_left _ (List.mem_append_right _ h)
  have nr : ∀ b ∈ newR, b ∈ ownP := fun _ h ↦ List.mem_append_right _ h
  have h0 : 0 < (claimsP W z ps sp s xi chi r).length := open_pos
  intro x hx
  unfold regR at hx
  rw [List.append_assoc _ takenP, List.append_assoc, List.append_assoc] at hx
  rcases List.mem_append.1 hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact outFr (by decide)
    · exact outFr (by decide)
    · exact outFr (by decide)
    · exact P.outOwn (n0 (aS, 0x3000) List.mem_cons_self) (by show 0 < 56 * _; omega) rfl (by show 56 * _ ≤ 0x3000; omega)
    · exact outFr (by decide)
    · exact P.outOwn (nr (aRc, 48) List.mem_cons_self) (by decide) rfl (Nat.le_refl _)
    · exact P.outOwn (nv (aOp, 0x400) List.mem_cons_self) (by decide) rfl (by decide)
    · exact P.outOwn (nv (aSl, 1536) (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide) rfl (Nat.le_refl _)
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨hx, h1⟩ := List.mem_filter.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_range.1 hi
    refine P.outOwn (n0 _ (sP_ok i (by omega)).2.2.2) (of_decide_eq_true h1) rfl ?_
    have hc := (open_ok P.vals) _ (List.mem_map_of_mem (f := pointOf W.layout.stackLog) (List.getElem_mem hi))
    show 24 * (pointOf W.layout.stackLog ((claimsP W z ps sp s xi chi r).getD i default)).lowPoint.length ≤ 0x400
    rw [List.getD_eq_getElem _ _ hi]
    have := hc.1
    omega
  rcases List.mem_append.1 hx with hx | hx
  · have hb := takP_P (takenP_sub x hx)
    exact P.outOwn hb (P.proc.parts.pos _ hb) rfl (Nat.le_refl _)
  · obtain rfl := List.mem_singleton.1 hx
    exact P.outOwn (ownK_P aPf_K) (by decide) rfl (Nat.le_refl _)

theorem Now.apart_all : (regR (claimsP W z ps sp s xi chi r).length fun i ↦ (pointOf W.layout.stackLog ((claimsP W z ps sp s xi chi r).getD i default)).lowPoint.length).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  refine regR_apart (by rw [show (claimsP W z ps sp s xi chi r).length = (openP W z ps sp s xi chi r).length from (List.length_map _).symm]; exact open_few) fun i ↦ ?_
  rw [List.getD_eq_getElem?_getD]
  rcases h : (claimsP W z ps sp s xi chi r)[i]? with _ | c
  · exact Nat.zero_le _
  · exact (open_ok P.vals _ (List.mem_map_of_mem (f := pointOf W.layout.stackLog) (List.mem_of_getElem? h))).1

theorem Now.taken_eq : (aP).taken dP = takenP := by
  have e : ∀ {o v : Nat}, (o, v) ∈ cw → wordOf dP (fA o) 8 = v := fun h ↦ (ProverAsm.Bus.X64.wordAt_of_usizeAt (wordC P.inCopy h)).2
  have e1 : wordOf dP (fA 720) 8 = 51200 := (ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Witness.BusEntry.vecAt_of (P.inP (fA 720, 24, ProverAsm.Witness.BusEntry.hdr 51200 aQ 51200) (List.mem_append_right _ List.mem_cons_self)) ⟨by decide, by decide, by decide, by decide⟩).2).2
  unfold PcsOpenArgs.taken OpenArgs.taken
  dsimp only [argsO]
  simp only [fo, Nat.reduceAdd]
  rw [e1, e (o := 1416) (v := 66) (by decide), e (o := 1440) (v := 11) (by decide), e (o := 1464) (v := 4095) (by decide), e (o := 1344) (v := 0) (by decide), e (o := 1400) (v := aCw.toNat) (by decide), e (o := 1392) (v := 114688) (by decide)]
  decide

end

#guard_axioms Now.late
#guard_axioms Now.out_all

end ProverAsm.Witness.OpeningCut
