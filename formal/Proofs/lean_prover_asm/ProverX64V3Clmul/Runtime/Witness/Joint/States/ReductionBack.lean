import ProverX64V3Clmul.Runtime.Witness.Joint.States.ReductionCut
import ProverAsm.Heavy

/-!
# `Witness::prove` has returned to `prove_execution`, with two threads

**`reduction_back_two`**: a state where `ReductionAt` holds, and a later one where `ReductionBack` holds of it, with a ready pool of two threads at both. So **`reduction_returned_two`**: the place `ReductionReturned` can be met.

Between the two: the library handed out two blocks, for the opening's point and its 64 slices; the transcript has the run of the specification (`keccak_run`), its proof in the same block.

**What it does not show**: that a run of `Witness::prove` goes from the first state to the second.
-/

namespace ProverAsm.Witness.ReductionCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.Bus.X64 (PsPre)
open ProverAsm.Statement.Bus (transcriptRun)
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr length_hdr vecAt_of holdsAt_append es)
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The opening's bytes -/

/-- The point's block and the slices'. -/
def aOp : BitVec 64 := 0x119506a0#64
def aSl : BitVec 64 := 0x11950ab0#64
def sizesV : List Nat := [0x400, 1536]
def newV : List (BitVec 64 × Nat) := [(aOp, 0x400), (aSl, 1536)]

theorem newV_eq : nexts 0x116df640 sizesX = 0x11950690 ∧ blocksAt 0x11950690 sizesV = newV ∧ nexts 0x11950690 sizesV ≤ 0x1c000000 ∧ (∀ n ∈ sizesV, 0 < n) ∧ LayOk newV ∧ ∀ r ∈ newV, 0 < r.2 ∧ 0x11950690 ≤ r.1.toNat := by decide +kernel

/-- **The opening.** -/
def opE (op : ProverAsm.Model.KeccakGkr.Opening) : List Ent := [(fA 2640, 48, hdr 42 aOp op.point.length ++ hdr 64 aSl op.slices.length), (aOp, 0x400, pad 0x400 (es op.point)), (aSl, 1536, pad 1536 (es op.slices))]

def regsV : List (BitVec 64 × Nat) := [(fA 2640, 48), (aOp, 0x400), (aSl, 1536)]

theorem places_op {op : ProverAsm.Model.KeccakGkr.Opening} : (opE op).map (fun e ↦ (e.1, e.2.1)) = regsV := rfl

theorem op_len {op : ProverAsm.Model.KeccakGkr.Opening} (h1 : op.point.length = 15) (h2 : op.slices.length = 64) : ∀ e ∈ opE op, e.2.2.length = e.2.1 := by
  intro e he
  simp only [opE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · dsimp only
    rw [List.length_append, length_hdr, length_hdr]
  · exact pad_len (by rw [length_es, h1]; decide)
  · exact pad_len (by rw [length_es, h2])

section
variable {d : DataMem} {op : ProverAsm.Model.KeccakGkr.Opening} {own : List (BitVec 64 × Nat)}

theorem op_in (H : ∀ e ∈ opE op, HoldsAt d e.1 e.2.2) (h1 : op.point.length = 15) (h2 : op.slices.length = 64) (ho : ∀ b ∈ newV, b ∈ own) : VecHeld own d (fA 2640) op.point ∧ VecHeld own d (off (fA 2640) 24) op.slices := by
  obtain ⟨g1, g2⟩ := holdsAt_append (H (fA 2640, 48, hdr 42 aOp op.point.length ++ hdr 64 aSl op.slices.length) List.mem_cons_self)
  rw [length_hdr] at g2
  have e1 : aOp.toNat = 0x119506a0 := rfl
  have e2 : aSl.toNat = 0x11950ab0 := rfl
  exact ⟨⟨aOp, ⟨(vecAt_of g1 ⟨by omega, by decide, by decide, by decide⟩).1, es_in (H (aOp, 0x400, pad 0x400 (es op.point)) (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega)⟩, .inr ⟨(aOp, 0x400), ho _ List.mem_cons_self, rfl, by show _ ≤ 0x400; omega⟩⟩,
    ⟨aSl, ⟨(vecAt_of g2 ⟨by omega, by decide, by decide, by decide⟩).1, es_in (H (aSl, 1536, pad 1536 (es op.slices)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (by omega)⟩, .inr ⟨(aSl, 1536), ho _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, by show _ ≤ 1536; omega⟩⟩⟩

end

theorem wit_free : ∀ r ∈ regsX, r ∈ newX ∨ r.1.toNat + r.2 ≤ (fA 2640).toNat := by decide

theorem next_x : nexts 0x10100750 sizesK = 0x11950690 := by
  show nexts 0x10100750 ((sizesT ++ sizesO) ++ sizesX) = _
  rw [(blocksAt_append _ _ _).2, next_o]
  exact newV_eq.1

/-- **The blocks and the bytes at the return.** -/
theorem partsV {W : Witness} {z : List E × E} {ps : ProverState} {q : List K} {a : BalanceArgs} {s : BusState} {xi : E} {ret : Nat} {sp5 : Sponge} {pf : List UInt8} {cs : List ProverAsm.Statement.Whir.StackPoint} {o : ProverAsm.Model.Orch.OutputClaim}
    {g : Nat → UInt64} {op : ProverAsm.Model.KeccakGkr.Opening} (P : Parts W sizesK ownK (restU W z ps q a s xi ret sp5 pf cs o ++ witE g)) (h1 : op.point.length = 15) (h2 : op.slices.length = 64) :
    Parts W (sizesK ++ sizesV) (ownK ++ newV) ((restU W z ps q a s xi ret sp5 pf cs o ++ witE g) ++ opE op) := by
  refine P.grow next_x newV_eq.2.1 newV_eq.2.2.1 newV_eq.2.2.2.1 ⟨newV_eq.2.2.2.2.1, fun r hr ↦ (newV_eq.2.2.2.2.2 r hr).1⟩ (op_len h1 h2) (by rw [places_op]; decide) fun e he ↦ ?_
  have h : (e.1, e.2.1) ∈ regsV := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
  rcases List.mem_cons.1 h with h | h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, h2]
    have hf : (fA 2640, 48) ∈ [(fA 480, 88), (fA 2640, 48)] := List.mem_cons_of_mem _ List.mem_cons_self
    refine .inl ⟨(free_ok _ hf).1, fun e' he' ↦ ?_⟩
    rcases List.mem_append.1 he' with he' | he'
    · refine (free_at' hf (e'.1, e'.2.1) ?_).imp_left (List.mem_append_left _)
      rw [← places_u (W := W) (z := z) (ps := ps) (q := q) (a := a) (s := s) (xi := xi) (ret := ret) (sp4 := sp5) (pf := pf) (cs := cs) (o := o)]
      exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he'
    · exact (wit_free (e'.1, e'.2.1) (List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he')).imp (List.mem_append_right _) .inl
  · exact .inr h

/-! ## The state -/

/-- The registers at the return. -/
def regsR' (i : BitVec 64) : Reg64s := { rsp := 0x3FE490, rbx := ⟨i⟩, rbp := 42, r15 := 0x3FE850 }

section
variable [Host] [End] {G C : Label → Nat} {σ σ2 : RtState} {d d2 : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 sp5 : Sponge} {bytes b3 : List UInt8} {ret : Nat} {f g : Nat → UInt64} {op : ProverAsm.Model.KeccakGkr.Opening}

/-- The bytes at the return. -/
abbrev restV (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp5 : Sponge) (pf : List UInt8) (ret : Nat) (g : Nat → UInt64) (op : ProverAsm.Model.KeccakGkr.Opening) : List Ent :=
  (restU W z ps q (argsE W ps sp) s xi ret sp5 pf (openP W z ps sp s xi chi r) o ++ witE g) ++ opE op

/-- **The state at the return**, from the call's. -/
structure Later (G C : Label → Nat) (σ σ2 : RtState) (d d2 : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp4 : Sponge)
    (bytes : List UInt8) (ret : Nat) (f g : Nat → UInt64) (op : ProverAsm.Model.KeccakGkr.Opening) (sp5 : Sponge) (b3 : List UInt8) : Prop where
  call : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret f g
  run : transcriptRun (keccakScript W o) sp4 = some (op, sp5, b3)
  len : b3.length = redN
  point : op.point.length = 15
  slices : op.slices.length = 64
  good : Good sp5
  more : More σ σ2 d d2 sizesK sizesV
  proc : Proc G C σ2 d2 W (sizesK ++ sizesV) (ownK ++ newV) (restV W z ps sp q s xi chi r o sp5 (ps.proof ++ bytes ++ b3) ret g op)

omit [Host] [End] in
theorem proof_le3 (V : RVals W z ps sp q s xi chi r o sp4 bytes) (h : b3.length = redN) : (ps.proof ++ bytes ++ b3).length ≤ 0x100000 := by
  have := V.short
  rw [List.length_append, h]
  have : redN = 29640 := by decide
  omega

theorem later_exists (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret f g) : ∃ σ2 d2 op sp5 b3, Later G C σ σ2 d d2 W z ps sp q s xi chi r o sp4 bytes ret f g op sp5 b3 := by
  have V := P.vals
  obtain ⟨op, sp5, b3, h1, h2, h3, h4, h5⟩ := keccak_run V
  have T := partsV (op := op) (partsK (g := g) (partsO (a := argsE W ps sp) (xi := xi) (ret := ret) V.base rfl V.point h5 (proof_le3 V h2) open_few (open_ok V) (out_ok V))) h3 h4
  obtain ⟨σ2, d2, h6, h7⟩ := step_exists P.proc T
  exact ⟨σ2, d2, op, sp5, b3, P, h1, h2, h3, h4, h5, h6, h7⟩

variable (L : Later G C σ σ2 d d2 W z ps sp q s xi chi r o sp4 bytes ret f g op sp5 b3)
include L

local notation "dV" => dmB d2 W (restV W z ps sp q s xi chi r o sp5 (ps.proof ++ bytes ++ b3) ret g op)
local notation "mK" => mB (regsK (colF W) (idxF W)) (dmK d W z ps sp q s xi chi r o sp4 bytes ret g)

theorem Later.holdsU {e : Ent} (he : e ∈ fixE W z ps q ++ (liveF W ++ (callE ret sp5 (ps.proof ++ bytes ++ b3) ++ inputE (argsE W ps sp) s xi))) : HoldsAt dV e.1 e.2.2 :=
  L.proc.holds (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))

theorem Later.inMem : InMem dV W z ps q := fun _ he ↦ L.proc.now.holds ((List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))))

theorem Later.inCall {e : Ent} (he : e ∈ callE ret sp5 (ps.proof ++ bytes ++ b3)) : HoldsAt dV e.1 e.2.2 := L.holdsU (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))

theorem Later.inOp : ∀ e ∈ opE op, HoldsAt dV e.1 e.2.2 := fun _ he ↦ L.proc.holds (List.mem_append_right _ he)

theorem Later.psPre : PsPre (held σ2) (fA 960) (psT sp5 (ps.proof ++ bytes ++ b3)) dV :=
  ps_in L.inMem (cap := 0x100000#64) (p := aPf) (fun _ he ↦ L.inCall (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))) (pad_at (L.inCall (e := (aPf, 0x100000, _)) (List.mem_cons_of_mem _ List.mem_cons_self))) L.good.2 L.good.1
    ⟨proof_le3 L.call.vals L.len, by decide, by decide, by decide⟩ (L.proc.live.2 (.inl (List.mem_append_left _ aPf_K))) (L.proc.mapped (by decide)) (L.proc.now.file.table _ ProverAsm.Witness.TwoState.rc_table).1

/-- The transcript. -/
theorem Later.now : TranscriptNow ((aPf, 0x100000) :: newV) (held σ2) dV (fA 960) ⟨sp4, ps.proof ++ bytes, [], (psT sp4 (ps.proof ++ bytes)).heap⟩ sp5 b3 := by
  refine ⟨L.good.1, ⟨0x100000#64, aPf⟩, L.psPre.1, fun b hb ↦ ?_⟩
  obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hb)
  exact List.mem_cons_self

omit [Host] [End] L in
/-- The blocks that the call gives back. -/
theorem named_v : (∀ b ∈ (aPf, 0x100000) :: newV, 0x400000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x40000000 ∧ 0 < b.2) ∧ LayOk ((aPf, 0x100000) :: newV) := by decide

omit [Host] [End] L in
/-- What the call writes of the lists: the transcript. -/
theorem written_v {sp' : Sponge} {pf : List UInt8} {e : Ent} (he : e ∈ callE ret sp' pf) : e = (0x3FE488#64, 8, w ret) ∨ ∀ p, InRange e.1 e.2.1 p → InRegions [(fA 2640, 48), (fA 960, 288), (aPf, 0x100000)] p := by
  have h : e = (0x3FE488#64, 8, w ret) ∨ (e.1, e.2.1) ∈ [(aPf, 0x100000), (fA 960, 240), (fA 1200, 8), (fA 1208, 8), (fA 1216, 8)] := (List.mem_cons.1 he).imp_right fun h ↦
    List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) h
  refine h.imp_right fun h p hp ↦ ?_
  have sub : ∀ r ∈ [(aPf, 0x100000), (fA 960, 240), (fA 1200, 8), (fA 1208, 8), (fA 1216, 8)], r = (aPf, 0x100000) ∨ ((fA 960).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (fA 960).toNat + 288) := by decide
  rcases sub _ h with h | h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, h2] at hp
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hp⟩
  · have hN : (fA 960).toNat = 0x3FE850 := by decide
    dsimp only at h
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hp
    exact ⟨(fA 960, 288), List.mem_cons_of_mem _ List.mem_cons_self, (NativeRustcX64.Sym.inRange_iff (by rw [hN]; decide)).2 (by dsimp only at *; omega)⟩

omit [Host] [End] L in
/-- The bytes that are in both states. -/
theorem common_v {sp' sp'' : Sponge} {pf pf' : List UInt8} {a : BalanceArgs} {cs : List ProverAsm.Statement.Whir.StackPoint} {e : Ent} (he : e ∈ restU W z ps q a s xi ret sp' pf cs o ++ witE g) :
    e ∈ restU W z ps q a s xi ret sp'' pf' cs o ++ witE g ∨ ∀ p, InRange e.1 e.2.1 p → InRegions [(fA 2640, 48), (fA 960, 288), (aPf, 0x100000)] p := by
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
      rcases List.mem_append.1 he with he | he
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ he))))
      rcases List.mem_append.1 he with he | he
      · refine (written_v he).imp_left fun h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))))
        rw [h]
        exact List.mem_cons_self
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))))
    · exact .inl (List.mem_append_left _ (List.mem_append_right _ he))
  · exact .inl (List.mem_append_right _ he)

omit [Host] [End] L in
/-- The registers that a callee keeps. -/
theorem regs_back (c i : BitVec 64) (a b : DataMem) : ∀ r, calleeSaved r = true → reg (mB (regsR' i) a) r = reg (mB (regsK c i) b) r := fun r hr ↦ by
  cases r <;> first | exact absurd hr (by decide) | rfl

/-- **The callee returned.** -/
theorem Later.back : Back ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) 2 pE wE tbP cellW (scW C) [(aPf, 0x100000)] [(fA 2640, 48), (fA 960, 288), (aPf, 0x100000)] mK (held σ2) ((aPf, 0x100000) :: newV) ⟨mB (regsR' (idxF W)) dV, retOf mK⟩ := by
  have low := L.call.low
  have hM := L.more.from'
  rw [next_x, newV_eq.2.1] at hM
  refine step_back L.call.proc L.proc L.more (fun e he ↦ (common_v he).imp (List.mem_append_left _) fun h p hp ↦ .inl (h p hp)) (fun e he ↦ ?_) (show (0x3FE490#64 : BitVec 64) = 0x3FE488#64 + 8#64 by decide) (fun r hr ↦ ?_) (fun b hb ↦ ?_) (fun b hb h1 ↦ ?_) named_v.2.2 fun b hb ↦ ?_
  · rcases List.mem_append.1 he with he | he
    · exact (common_v he).imp_right fun h p hp ↦ .inl (h p hp)
    · refine .inr fun p hp ↦ ?_
      have h : (e.1, e.2.1) ∈ regsV := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
      rcases List.mem_cons.1 h with h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [h1, h2] at hp
        exact .inl ⟨_, List.mem_cons_self, hp⟩
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
        exact .inr (hM _ h i hi)
  · cases r <;> first | exact absurd hr (by decide) | exact regs_back _ _ _ _ _ rfl
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact List.mem_append_left _ aPf_K
    · exact List.mem_append_right _ hb
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact List.mem_cons_self
    · have h2 := (blocksAt_at sizesK 0x10100750 (by rw [next_x]; decide) b ((L.call.proc.parts.blocks b).2 h1)).2
      have h3 := (newV_eq.2.2.2.2.2 b hb)
      rw [next_x] at h2
      omega
  · obtain ⟨h1, h2, h3⟩ := named_v.1 b hb
    refine low.offStack (by unfold NoWrap; omega) h3 fun p hp ↦ .inr ?_
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hp
    omega

/-- **All clauses of `ReductionBack` hold.** -/
theorem Later.reductionBack : ReductionBack ProverAsm.Witness.States.holeLib (sC - 2944) tbP cellW (C scratchDtpoffLabel) (keccakSteps W) (keccakColumn W) (callK C σ W o sp4 (ps.proof ++ bytes) f g mK) ⟨mB (regsR' (idxF W)) dV, retOf mK⟩ := by
  obtain ⟨h1, h2⟩ := op_in L.inOp L.point L.slices (own := (aPf, 0x100000) :: newV) fun _ h ↦ List.mem_cons_of_mem _ h
  refine ⟨held σ2, (aPf, 0x100000) :: newV, op, sp5, b3, L.back, L.run, L.now, h1, h2, (aPf, 0x100000) :: newV, ?_, nodup_of named_v.2 fun b hb ↦ (named_v.1 b hb).2.2, fun _ h ↦ h⟩
  have g := L.inOp (fA 2640, 48, hdr 42 aOp op.point.length ++ hdr 64 aSl op.slices.length) List.mem_cons_self
  obtain ⟨g1, g2⟩ := holdsAt_append g
  rw [length_hdr] at g2
  have e1 := (vec_one (vecAt_of g1 ⟨by rw [L.point]; decide, by decide, by decide, by decide⟩) (by decide)).1
  have e2 := (vec_one (vecAt_of g2 ⟨by rw [L.slices], by decide, by decide, by decide⟩) (by decide)).1
  have e3 : proofFree dV (fA 960) = [aPf] := by
    obtain ⟨-, ⟨⟨w1, w2, -, -⟩, -⟩, -⟩ := L.psPre.1
    unfold proofFree
    rw [vecFree_at w1 w2]
    rfl
  show [aPf, aOp, aSl] = proofFree dV (fA 960) ++ ProverX64V3Clmul.DropGlue.vecFree dV (fA 2640) ++ ProverX64V3Clmul.DropGlue.vecFree dV (off (fA 2640) 24)
  rw [e1, e2, e3]
  rfl

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **`Witness::prove` can have returned**: a state where `ReductionAt` holds, and one where `ReductionBack` holds of it, with a ready pool of two threads at both. -/
theorem reduction_back_two : ∃ cd S σ pool wp tb cell off sc mx v r o σ' pool' wp' sc' own q stack bufs zb sp bytes b ptrs c st st', Placed execCode cd ∧
    ReductionAt cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx v r o σ' 2 pool' wp' sc' own q stack bufs zb sp bytes b ptrs c st ∧
    ReductionBack ProverAsm.Witness.States.holeLib (S - 2944) tb cell off (keccakSteps v.W) (keccakColumn v.W) c st' ∧ PoolReady σ' 2 pool' wp' cell sc' st.data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  obtain ⟨σ, d, W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, f, g, P⟩ := now_exists (retW cd)
  obtain ⟨σ2, d2, op, sp5, b3, L⟩ := later_exists P
  exact ⟨cd, _, _, _, _, _, _, _, _, _, _, r, o, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, P.reductionAt cd, L.reductionBack, P.proc.now.ready, P.proc.now.second⟩

/-- **The place `ReductionReturned` is met** by an execution that has the two states. -/
theorem reduction_returned_two : ∃ cd S σ pool wp tb cell off sc mx r i j, Placed execCode cd ∧ ReductionReturned cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx r i j := by
  obtain ⟨cd, S, σ, pool, wp, tb, cell, off, sc, mx, v, e, o, σ', pool', wp', sc', own, q, stack, bufs, zb, sp, bytes, b, ptrs, c, st, st', hc, h1, h2, -⟩ := reduction_back_two
  exact ⟨cd, S, σ, pool, wp, tb, cell, off, sc, mx, fun n ↦ if n = 0 then st else st', 0, 1, hc, v, e, o, σ', 2, pool', wp', sc', own, q, stack, bufs, zb, sp, bytes, b, ptrs, c, 0, Nat.le_refl _, Nat.zero_le _, h1, h2⟩

#guard_axioms reduction_back_two
#guard_axioms reduction_returned_two

end ProverAsm.Witness.ReductionCut
