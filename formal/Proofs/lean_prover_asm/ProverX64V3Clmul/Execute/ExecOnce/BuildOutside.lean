module

public import ProverX64V3Clmul.Execute.ExecOnce.BuildFirst
public import ProverX64V3Clmul.Runtime.FirstOutLibrary
public import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Contract.Prove.ReadyNames
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
public import ProverX64V3Clmul.Runtime.OwnEndMask
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public meta import ProverAsm.Runtime.X64.MaskedCall
public meta import ProverX64V3Clmul.Runtime.BodyOff

/-!
# The build in one execution, each arrival at a cut outside the dispatches with its claim (x86-64)

**`build_outside`**: an execution `r` that is at 118 of `prove_execution` with the facts of `Entry` comes to 1856, to 2009 and to 2656, in this order, each with its claim, or to a stop of the build. **Each place before, from the last cut on, at the next cut's address is inside a dispatch of the pool** (`InDispatch`): `r` has
called `drain`, and the end that `drain`'s contract names has not come. So a run that is at a cut without its claim outside the dispatches does not meet this, whatever it does later.

Each stretch has a dispatch: two before 1856, one before 2009, and those of the table fills and of the counters before 2656. `BuildFirst.lean` has the stretches with no place before at the cut's address at all, but with `drain`'s contract at the host with data at the cut as a premise (`hB`), which says that no dispatch passes the cut. Here it is not.

**How**: each stretch is a theorem for each host. It is taken at `standHost`, where a run stands still at a wrong arrival (`first_outside`). `World`: all that a stretch takes at a host; `world_here`, `world_stand`: the two hosts have it.

**Premises**: the C library's answers (`LibraryAnswers`), and that the setup of `POOL` and the stub of `__tls_get_addr` pass neither the cut nor `drain`'s entry (`PassesNot`). Both are facts on code with no dispatch in it.

**Not said**: where a run goes inside a dispatch. **Not shown**: a state that has all these premises at once.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverX64V3Clmul.DispKit ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (RunCode ListPlaced)
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)
open ProverX64V3Clmul.Runtime (holeRt withHole)
open ProverX64V3Clmul.Prove (CpuProveExecution.code)
open ProverAsm.Statement.X64 (poolFns)

/-- The functions that the build runs, but the library's. -/
private def calleeBodies : List (List Directive) :=
  [ProverX64V3Clmul.Pool.Closure0Closure0.code, ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code, ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code, ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code, ProverX64V3Clmul.Keccak.WitnessXor.code, ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code, ProverX64V3Clmul.Witness.Closure5Closure2.code, ProverX64V3Clmul.Runtime.ReserveCore.code, ProverX64V3Clmul.Runtime.FinishGrowCore.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure0.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure05.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure03.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure04.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure02.code, ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code, ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code, ProverX64V3Clmul.Isa.RustcRustAlloc.code, ProverX64V3Clmul.Witness.TableFill.code, ProverX64V3Clmul.Witness.TableFill2.code, ProverX64V3Clmul.Witness.TableFill3.code, ProverX64V3Clmul.Witness.TableFill4.code, ProverX64V3Clmul.Witness.TableFill5.code, ProverX64V3Clmul.Witness.Closure0Closure22.code, ProverX64V3Clmul.Witness.Closure0Closure23.code, ProverX64V3Clmul.Witness.Closure2Closure2.code, ProverX64V3Clmul.Witness.Closure0Closure24.code, ProverX64V3Clmul.Witness.Closure0Closure2.code, ProverX64V3Clmul.Keccak.Keccak256KeccakF.code, ProverX64V3Clmul.Verifier.FieldClmul.code, ProverX64V3Clmul.Field.F64Inv.code, ProverX64V3Clmul.Field.Gf264Frobenius.code, ProverX64V3Clmul.Witness.TablePadding3.code, ProverX64V3Clmul.Witness.TablePadding4.code, ProverX64V3Clmul.Witness.TablePadding2.code, ProverX64V3Clmul.Witness.TablePadding5.code, ProverX64V3Clmul.Witness.TablePadding.code, ProverX64V3Clmul.Witness.TableNCommittedColumns5.code, ProverX64V3Clmul.Witness.TableNCommittedColumns.code, ProverX64V3Clmul.Witness.TableNCommittedColumns2.code, ProverX64V3Clmul.Witness.TableNCommittedColumns3.code, ProverX64V3Clmul.Witness.TableNCommittedColumns4.code]

private theorem callee_apart : (calleeBodies.all fun F ↦ apart F CpuProveExecution.code && apart F ProverX64V3Clmul.Pool.ParallelDrain.code) = true := by heavy_decide

private theorem drain_one : ∃ i, ProverX64V3Clmul.Pool.ParallelDrain.code[1]? = some (.instr i) := by
  have h : (match ProverX64V3Clmul.Pool.ParallelDrain.code[1]? with | some (.instr _) => true | _ => false) = true := by heavy_decide
  split at h
  · next i hi => exact ⟨i, hi⟩
  · cases h

private theorem drain_sites : (siteOk ProverX64V3Clmul.Pool.ParallelDrain.code 0 && apart CpuProveExecution.code ProverX64V3Clmul.Pool.ParallelDrain.code) = true := by heavy_decide

private theorem drain_zero : ProverX64V3Clmul.Pool.ParallelDrain.code[0]? = some (.label drainLabel) := by
  have h : (match ProverX64V3Clmul.Pool.ParallelDrain.code[0]? with | some (Kraken.Directive.label l) => l == drainLabel | _ => false) = true := by heavy_decide
  split at h
  · next l hl => rw [hl, eq_of_beq h]
  · cases h

@[expose] public section

/-- **The facts at the cuts are the same at the hosts `H` and `H'`.** -/
structure Same (H H' : Host) : Prop where
  labels : SameLabels H H'
  start : @WarmStartAt H' = @WarmStartAt H
  coldStart : @ColdStartAt H' = @ColdStartAt H
  cold18 : @Cx.Cold1856 H' = @Cx.Cold1856 H
  warm18 : @Cx.Warm1856 H' = @Cx.Warm1856 H
  cold20 : @Cx.Cold2009 H' = @Cx.Cold2009 H
  warm20 : @Cx.Warm2009 H' = @Cx.Warm2009 H
  w18 : @Warm18 H' = @Warm18 H
  w20 : @Warm20 H' = @Warm20 H
  ended : @Cx.Ended H' = @Cx.Ended H
  failStop : @FailStop H' = @FailStop H

end

public section

theorem Same.refl (H : Host) : Same H H := ⟨⟨rfl, fun _ ↦ rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **They are the same at the host that stands still.** -/
theorem Same.stand {H : Host} {B : Int64 → Prop} {D : Int64} {r : Nat → MachineState} {p l : Nat} : Same H (standHost H B D r p l) := by
  have hs : SameLabels H (standHost H B D r p l) := ⟨standHost_labels, standHost_addrOf⟩
  refine ⟨hs, warmStartAt_same hs, ?_, cold1856_same hs, warm1856_same hs, cold2009_same hs, warm2009_same hs, warm18_same hs, warm20_same hs, ended_same hs, ?_⟩
  · have h1 : @ImageOffFrame (standHost H B D r p l) = @ImageOffFrame H := by
      delta ImageOffFrame
      rw [hs.inst]
    funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
    unfold ColdStartAt
    simp only [warmStartAt_same hs, imageList_same hs, h1, congrArg @ImageLink hs.inst, congrArg @ColdAt hs.inst]
  · funext st
    unfold FailStop
    rw [hs.inst]
    rfl

end

public section

/-! ## The stretches with no pool at 118 -/

section
variable {H H' : Host} {rt : Runtime} {S Sr Sd S2 Sm Si off n cd : Nat} {σ : RtState} {tb : BitVec 64} {line : BitVec 64 × Nat} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {m : MachineData}
  {kt kj kR kL kn kc km kr kf kb kl ka : Nat} {G : MachineState → Prop} {s e : MachineState}

/-- **118 to 1856**: the run comes to 1856 has the cut's facts, with no pool or with one that the build set up, or a stop comes before it. -/
private theorem cold_to1856 (hsm : Same H H') (hG : ∀ e, @FailStop H e → G e) (hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) G) (Z : @ColdStartAt H n rt S σ tb off prog κ img steps a line m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hn : n < 2 ^ 64) (hd : σ.tls 0 = tb) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hc : BuildCodeBut 1856 cd kt kj kR kL kn kc km) (hcs : Callees1856 kr kf kb kl kn)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) :
    Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) (fun s ↦ (@Cx.Cold1856 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s ∨ @Cx.Warm1856 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s) ∨ G s)
      ⟨m, @Host.addrOf H (cd + 118)⟩ := by
  have hF : ∀ e, FailStop e → G e := by rw [hsm.failStop]; exact hG
  obtain ⟨W, hl, hr, hi, hco⟩ : ColdStartAt n rt S σ tb off prog img steps a line m := by rw [hsm.coldStart]; exact Z
  have h := (coldCxS_env hF hup W hL hspan hl hr hi hco hn C hc hcs).to1856 (coldCxS_head hF C hd hpA hcs)
  simp only [hsm.cold18, hsm.warm18] at h
  rw [hsm.labels.addr] at h
  exact h

/-- **1856 to 2009**: the run comes to 2009 has the steps' lanes, or a stop comes before it. -/
private theorem cold_to2009 (hsm : Same H H') (hG : ∀ e, @FailStop H e → G e) (hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) G) (Z : @ColdStartAt H n rt S σ tb off prog κ img steps a line m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hn : n < 2 ^ 64) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hc : BuildCodeBut 2010 cd kt kj kR kL kn kc km) (hcs : Callees1856 kr kf kb kl kn)
    (h : @Cx.Cold1856 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s ∨ @Cx.Warm1856 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s) :
    Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) (fun e ↦ G e ∨ e.pc = @Host.addrOf H (cd + 2009) ∧ (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m).Lanes s.data e.data ∧
      (@Cx.Cold2009 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s e ∨ @Cx.Warm2009 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s e)) s := by
  have hF : ∀ e, FailStop e → G e := by rw [hsm.failStop]; exact hG
  obtain ⟨W, hl, hr, hi, hco⟩ : ColdStartAt n rt S σ tb off prog img steps a line m := by rw [hsm.coldStart]; exact Z
  have h := (coldCxS_env hF hup W hL hspan hl hr hi hco hn C hc hcs).to2009 (s := s) (by rw [hsm.cold18, hsm.warm18]; exact h)
  simp only [hsm.cold20, hsm.warm20, hsm.labels.addr] at h
  exact h

/-- **2009 to 2656**: the run comes to 2656 has the build's result, or a stop comes before it. -/
private theorem cold_to2656 (hsm : Same H H') (hG : ∀ e, @FailStop H e → G e) (hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) G) (Z : @ColdStartAt H n rt S σ tb off prog κ img steps a line m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hn : n < 2 ^ 64) (h2 : 2 ≤ n) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hc : BuildCodeBut 2656 cd kt kj kR kL kn kc km) (hcs : Callees1856 kr kf kb kl kn) (hfc : S4.FillsCode)
    (h : @Cx.Cold2009 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s e ∨ @Cx.Warm2009 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s e) :
    Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) (fun st ↦ G st ∨ st.pc = @Host.addrOf H (cd + 2656) ∧ @Cx.Ended H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s.data st.data) e := by
  have hF : ∀ e, FailStop e → G e := by rw [hsm.failStop]; exact hG
  obtain ⟨W, hl, hr, hi, hco⟩ : ColdStartAt n rt S σ tb off prog img steps a line m := by rw [hsm.coldStart]; exact Z
  have h := (coldCxS_env hF hup W hL hspan hl hr hi hco hn C hc hcs).to2656 (coldCxS_fills_named hup C hfc).1 (fun T p wp' sc ho ↦ C.fills hc.main hfc G m.dmem T p wp' sc ho) h2 (s := s) (e := e)
    (by rw [hsm.cold20, hsm.warm20]; exact h)
  simp only [hsm.ended, hsm.labels.addr] at h
  exact h

end

/-! ## The stretches from a start with a pool -/

section
variable {H H' : Host} {rt : Runtime} {S Sr Sd S2 Sm Si tlsOff T cd : Nat} {σ : RtState} {tb pool wp : BitVec 64} {sc : Scratches} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {m : MachineData}
  {kt kj kR kL kn kc km kr kf kb kl ka : Nat} {s e : MachineState}

private theorem warm_to1856 (hsm : Same H H') (W : @WarmStart H rt S σ tb tlsOff prog κ img steps a T pool wp sc m) (hspan : a.run.span < 2 ^ 60) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hc : BuildCodeBut 1856 cd kt kj kR kL kn kc km) (hcs : Callees1856 kr kf kb kl kn) (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) :
    Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) (fun s ↦ @Warm18 H rt S cd σ T pool wp tb sc a m s ∨ @FailStop H s) ⟨m, @Host.addrOf H (cd + 118)⟩ := by
  have W' : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m := by unfold WarmStart; rw [hsm.start]; exact W
  have h := W'.to1856 hspan C hc hpA hcs
  simp only [hsm.w18, hsm.labels.addr, hsm.failStop] at h
  exact h

private theorem warm_to2009 (hsm : Same H H') (W : @WarmStart H rt S σ tb tlsOff prog κ img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hc : BuildCodeBut 2010 cd kt kj kR kL kn kc km) (h : @Warm18 H rt S cd σ T pool wp tb sc a m s) :
    Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) (fun e ↦ @FailStop H e ∨ e.pc = @Host.addrOf H (cd + 2009) ∧ KsAt e.data.dmem (windowBase s.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧ @Warm20 H rt S cd σ T pool wp tb sc a m s e) s := by
  have W' : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m := by unfold WarmStart; rw [hsm.start]; exact W
  have h := W'.to2009 hL hspan C hc (s := s) (by rw [hsm.w18]; exact h)
  simp only [hsm.w20, hsm.labels.addr, hsm.failStop] at h
  exact h

private theorem warm_to2656 (hsm : Same H H') (W : @WarmStart H rt S σ tb tlsOff prog κ img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hc : BuildCodeBut 2656 cd kt kj kR kL kn kc km) (hfc : S4.FillsCode) (h : @Warm20 H rt S cd σ T pool wp tb sc a m s e) :
    Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) (fun st ↦ @FailStop H st ∨ st.pc = @Host.addrOf H (cd + 2656) ∧
      @BuildPostTabs (@instLabelsOfHost H) rt S σ T pool wp (tb + @addrOf (@instLabelsOfHost H) workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m st.data ∧ StackAt (stackQ s.data) st.data) e := by
  have W' : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m := by unfold WarmStart; rw [hsm.start]; exact W
  have h := W'.to2656 hL hspan C hc hfc (s := s) (e := e) (by rw [hsm.w20]; exact h)
  simp only [hsm.labels.addr, hsm.failStop] at h
  rw [hsm.labels.inst] at h
  exact h

end


/-! ## What a stretch takes at a host -/

/-- **`drain` is placed**: it is in the list of the prover's functions. -/
theorem drain_placed [Host] (hl : ListPlaced) : ∃ kd, Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd := by
  have h : (ProverX64V3Clmul.Pool.ParallelDrain.entryLabel, ProverX64V3Clmul.Pool.ParallelDrain.code) ∈ poolFns := by
    unfold poolFns
    simp only [List.mem_cons, true_or, or_true]
  exact hl _ (List.mem_flatten.2 ⟨poolFns, List.mem_of_getElem? (i := 8) rfl, h⟩)

/-- **The code of the build at the host**, `prove_execution` but for its directive `e`. -/
@[expose] def Codes [Host] (e k : Nat) : Prop :=
  ∃ kt kj kR kL kn kc km kr kf kb kl ka, BuildCodeBut e k kt kj kR kL kn kc km ∧ Callees1856 kr kf kb kl kn ∧ Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka ∧ S4.FillsCode

private theorem codes_of {H H' : Host} {e k : Nat} (op : ∀ {F : List Directive} {j : Nat}, apart F CpuProveExecution.code = true → apart F ProverX64V3Clmul.Pool.ParallelDrain.code = true → @Placed H F j → @Placed H' F j)
    (K : @RunCode H k) (hb : @PlacedBut H' e CpuProveExecution.code k) : @Codes H' e k := by
  have op : ∀ (i : Nat) {F : List Directive} {j : Nat}, calleeBodies[i]? = some F → @Placed H F j → @Placed H' F j := fun i F j hi hp ↦ by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 callee_apart F (List.mem_of_getElem? hi))
    exact op h1 h2 hp
  let _ := H'
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, ⟨-, a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, ⟨s1, s2, s3, s4, s5⟩, b3, b4, b5⟩⟩ := @RunCode.build H _ K
  obtain ⟨ka, hka⟩ := @RunCode.alloc H _ K
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ⟨p0, p1, p2, p3, p4⟩, ⟨q0, q1, q2, q3, q4⟩⟩ := @RunCode.fills H _ K
  exact ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, ka, ⟨hb, op 0 rfl a1, op 1 rfl a2, op 2 rfl a3, op 3 rfl a4, op 4 rfl a5, op 5 rfl a6, op 6 rfl a7⟩,
    ⟨op 7 rfl b1, op 8 rfl b2, ⟨s1.imp fun _ ↦ op 9 rfl, s2.imp fun _ ↦ op 10 rfl, s3.imp fun _ ↦ op 11 rfl, s4.imp fun _ ↦ op 12 rfl, s5.imp fun _ ↦ op 13 rfl⟩, op 14 rfl b3, op 15 rfl b4, op 4 rfl b5⟩, op 16 rfl hka,
    ⟨c0.imp fun _ ↦ op 17 rfl, c1.imp fun _ ↦ op 18 rfl, c2.imp fun _ ↦ op 19 rfl, c3.imp fun _ ↦ op 20 rfl, c4.imp fun _ ↦ op 21 rfl, c5.imp fun _ ↦ op 22 rfl, c6.imp fun _ ↦ op 23 rfl, c7.imp fun _ ↦ op 24 rfl, c8.imp fun _ ↦ op 25 rfl, c9.imp fun _ ↦ op 26 rfl, c10.imp fun _ ↦ op 27 rfl, c11.imp fun _ ↦ op 28 rfl, c12.imp fun _ ↦ op 29 rfl, c13.imp fun _ ↦ op 30 rfl, ⟨p0.imp fun _ ↦ op 31 rfl, p1.imp fun _ ↦ op 32 rfl, p2.imp fun _ ↦ op 33 rfl, p3.imp fun _ ↦ op 34 rfl, p4.imp fun _ ↦ op 35 rfl⟩, ⟨q0.imp fun _ ↦ op 36 rfl, q1.imp fun _ ↦ op 37 rfl, q2.imp fun _ ↦ op 38 rfl, q3.imp fun _ ↦ op 39 rfl, q4.imp fun _ ↦ op 40 rfl⟩⟩⟩

private theorem poolSpec_of [Host] {rt : Runtime} {S off : Nat} {tb : BitVec 64} (h : PoolInitEnds rt S tb off) : PoolInitSpec rt S tb off :=
  poolInitSpec_iff.2 fun σ T m hm ↦ (h σ T m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The library of the build from the C library's answers**, the contract of `drain` and the setup of `POOL`. -/
private theorem coldLibs_of [Host] {rt : Runtime} {S off : Nat} {tb : BitVec 64} (L : LibraryAnswers rt rt.budget tb) (hp : PltJmp "__tls_get_addr") (hd : DrainSpec rt (rt.budget + 51888) (tb + addrOf workerIdDtpoffLabel) off)
    (pool : PoolInitEnds rt rt.budget tb off) (hS : rt.budget + 124488 ≤ S) : ColdLibsDf rt S rt.budget (rt.budget + 51888) (max rt.budget 39656) rt.budget (rt.budget + 8) tb off := by
  obtain ⟨A, hb⟩ := L.contracts hp
  have hm : MemSpecs rt rt.budget := ⟨A.memcpy, A.memmove, A.memset, hb⟩
  have hup := pool.up (Nat.le_add_right rt.budget 8)
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  exact {
    malloc := A.malloc
    calloc := A.calloc
    realloc := A.realloc
    aligned := A.memalign
    free := A.free
    memset := hm.fill
    memcpy := hm.copy
    memcpyM := hm.copy
    mem := hm
    tls := A.tls
    plt := hp
    drain := hd
    lone := ⟨hm, hp, A.tls, A.cxa, A.memalign, A.malloc, A.calloc, A.free, A.realloc⟩
    df := hup
    pool := poolSpec_of hup
    si8 := by omega
    si := by omega
    pad := by omega
    copyM := by omega
    budget := by omega
    claim := by omega
    linear := by omega
    fillB := by omega
    fillS := by omega
    fillD := by omega
    fillL := by omega
    fillI := by omega }

/-- The setup of `POOL` at the host `H'`, its ends those in `Ep` that a run of `H` from `s` reaches. -/
private theorem poolTied {H H' : Host} (hi : @instLabelsOfHost H' = @instLabelsOfHost H) (un : ∀ {R : MachineState → Prop} {s s' : MachineState}, @RunsBy H' (@Host.exe H') R s s' → @RunsBy H (@Host.exe H) R s s') {Ep : MachineState → Prop} {rt : Runtime} {Si off : Nat} {tb : BitVec 64}
    (h : @PoolInitIn H' Ep rt Si tb off) (s : MachineState) : @PoolInitIn H' (@ColdTiedOf H Ep rt Si tb off s) rt Si tb off := by
  unfold PoolInitIn CallOrStop at h ⊢
  rw [hi] at h ⊢
  intro σ T m hm
  by_cases hr : @Runs H (@Host.exe H) s ⟨m, @Kraken.label! (@instLabelsOfHost H) poolInitLabel⟩
  · refine eventually_weaken _ _ _ _ (fun st ⟨h1, h2⟩ ↦ ?_) (@eventually_runsBy H' _ (Returned (fun m m' ↦ (∃ σ' p wp, @PoolInitPost (@instLabelsOfHost H) rt Si off σ T m m' σ' p wp) ∧ m'.df = false) m) _ _ (fun _ h' ↦ .inl h') (h σ T m hm))
    exact h1.imp_right fun hs ↦ .inl (.inr ⟨σ, T, hs, m, hm, hr, un h2⟩)
  · exact .done _ (.inr (.inr hr))

/-- **All that a stretch of the build takes at the host `H'`**, where `prove_execution` is placed but for its directive `e`: the facts at the cuts are those of `H`, the code, the library, and the setup of `POOL` with the ends `G`. -/
private structure World (H H' : Host) (e k : Nat) (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) (d : DataMem) (G : MachineState → Prop) : Prop where
  same : Same H H'
  codes : @Codes H' e k
  libs : @ColdLibsDf H' rt S rt.budget (rt.budget + 51888) (max rt.budget 39656) rt.budget (rt.budget + 8) tb off
  pool : @PoolInitIn H' G (holeRt rt d) (rt.budget + 8) tb off

section
variable [H : Host] {k kd Sw S off : Nat} {rt : Runtime} {tb : BitVec 64} {r : Nat → MachineState} {d : DataMem} {s : MachineState}

private theorem world_here {e : Nat} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (K : RunCode k) (C : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdf : LibDf rt rt.budget tb off)
    (hS : rt.budget + 124488 ≤ S) (hSw : rt.budget + 51888 ≤ Sw) : World H H e k rt S tb off d (ColdTiedOf (OrOff (PoolOwn r rt tb off) r) (holeRt rt d) (rt.budget + 8) tb off s) where
  same := .refl H
  codes := codes_of (fun _ _ h ↦ h) K K.main.but
  libs := ColdLibsDf.of_contracts C hdf hS hSw
  pool := poolTied rfl id (((setupsEnd_own hr hbase hdf).pool (Nat.le_add_right _ 8) (poolSpec_of (hdf.pool.up (Nat.le_add_right _ 8))) (hdf.pool.up (Nat.le_add_right _ 8))).hole d) s

omit H in
private theorem cut_codes' : ([(118, 119), (1856, 1856), (2009, 2010), (2656, 2656)].all fun p ↦ (match CpuProveExecution.code[p.2]? with | some (Kraken.Directive.instr _) => true | _ => false) && siteOk CpuProveExecution.code p.1 &&
    (p.1 == p.2 || p.1 + 1 == p.2 && match CpuProveExecution.code[p.1]? with | some (.label _) => true | _ => false)) = true := by heavy_decide

/-- **The instruction `e` of the cut `n`**: it is at the cut's address. -/
theorem cut_at {e n : Nat} (hp : Placed CpuProveExecution.code k) (hn : (n, e) ∈ [(118, 119), (1856, 1856), (2009, 2010), (2656, 2656)]) :
    ((∃ i, CpuProveExecution.code[e]? = some (.instr i)) ∧ siteOk CpuProveExecution.code n = true) ∧ Host.addrOf (k + e) = Host.addrOf (k + n) := by
  have h := List.all_eq_true.1 cut_codes' _ hn
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨?_, h2⟩, ?_⟩
  · split at h1
    · next i hi => exact ⟨i, hi⟩
    · cases h1
  · rcases h3 with rfl | ⟨rfl, h3⟩
    · rfl
    · split at h3
      · next l hl => exact addrOf_label (hp.1.getElem?_of hl rfl)
      · cases h3

/-- **`drain`'s entry**: its address, which is not one of the C library's. -/
theorem drain_at (hkd : Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) : Kraken.label! drainLabel = Host.addrOf (kd + 0) ∧ siteOk ProverX64V3Clmul.Pool.ParallelDrain.code 0 = true ∧ apart CpuProveExecution.code ProverX64V3Clmul.Pool.ParallelDrain.code = true ∧
    ¬ Host.library.entry (Kraken.label! drainLabel) := by
  have h := drain_sites
  simp only [Bool.and_eq_true] at h
  have hdl : Kraken.label! drainLabel = Host.addrOf (kd + 0) := hkd.label drain_zero
  obtain ⟨_, h1⟩ := drain_one
  exact ⟨hdl, h.1, h.2, hdl ▸ label_noLib hkd drain_zero h1⟩

/-- **At the host that stands still at a wrong arrival at the cut `n`.** -/
private theorem world_stand {e n p l : Nat} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (K : RunCode k) (hkd : Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (L : LibraryAnswers rt rt.budget tb)
    (C : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdf : LibDf rt rt.budget tb off) (hS : rt.budget + 124488 ≤ S) (hSw : rt.budget + 51888 ≤ Sw) (hn : (n, e) ∈ [(118, 119), (1856, 1856), (2009, 2010), (2656, 2656)])
    (P : PassesNot (fun a ↦ a = Host.addrOf (k + n) ∨ a = Kraken.label! drainLabel) rt tb off) (ho : ¬ InDispatch rt rt.budget Sw (tb + addrOf workerIdDtpoffLabel) off r p l) :
    World H (standHost H (· = Host.addrOf (k + n)) (Kraken.label! drainLabel) r p l) e k rt S tb off d (ColdTiedOf (OrOff (PoolOwn r rt tb off) r) (holeRt rt d) (rt.budget + 8) tb off s) := by
  obtain ⟨⟨⟨i, hi⟩, hsite⟩, haddr⟩ := cut_at K.main hn
  have S := drain_sites
  simp only [Bool.and_eq_true] at S
  obtain ⟨d0, dx⟩ := S
  have hdl : Kraken.label! drainLabel = Host.addrOf (kd + 0) := hkd.label drain_zero
  have hlen : e < CpuProveExecution.code.length := (List.getElem?_eq_some_iff.1 hi).1
  have hze : 0 < Host.layout.size (k + e) := instr_size_pos (((List.isInfixAt_iff_getElem?.1 K.main.1 e hlen).trans (List.getElem?_eq_getElem hlen).symm).trans hi)
  have hB : ∀ a, a = Host.addrOf (k + n) → ¬ Host.library.entry a := fun a ha ↦ by rw [ha, ← haddr]; exact instr_noLib K.main hi
  have hD : ¬ Host.library.entry (Kraken.label! drainLabel) := by
    obtain ⟨_, h1⟩ := drain_one
    rw [hdl]
    exact label_noLib hkd drain_zero h1
  have offD : ¬ InBody k CpuProveExecution.code.length (Kraken.label! drainLabel) := hdl ▸ off_site (offOk_mk dx d0 (Nat.le_refl _)) K.main hkd
  have hBD : ¬ Kraken.label! drainLabel = Host.addrOf (k + n) := fun h ↦ offD ⟨e, hlen, hze, h.trans haddr.symm⟩
  have hw := C.2.1 (rt.budget + 51888) (Nat.le_add_right _ _) hSw
  refine ⟨.stand, codes_of (fun {F j} h1 h2 hp ↦ standHost_placed (hp.mask fun q hq hz he ↦ ?_)) K ?_, ?_, ?_⟩
  · rcases he with he | he
    · exact off_site (offOk_mk h1 hsite (Nat.le_refl _)) hp K.main ⟨q, hq, hz, Eq.symm he⟩
    · exact off_site (offOk_mk h2 d0 (Nat.le_refl _)) hp hkd ⟨q, hq, hz, (Eq.symm hdl).trans (Eq.symm he)⟩
  · refine placedBut_masked (M := AtBad fun a ↦ a = Host.addrOf (k + n) ∨ a = Kraken.label! drainLabel) K.main hi (.inl haddr) fun j hj hne hz he ↦ ?_
    rcases he with he | he
    · exact hne (Nat.add_left_cancel (addr_unique hz hze (Eq.trans he haddr.symm)))
    · exact offD ⟨j, hj, hz, Eq.symm he⟩
  · refine @coldLibs_of (standHost H (· = Host.addrOf (k + n)) (Kraken.label! drainLabel) r p l) _ _ _ _ (standHost_answers hB hD L) (standHost_stub hB hD P.stub) ?_ (standHost_pool hB hD L.record.entry P.pool) hS
    rw [standHost_labels]
    exact standHost_drain_of L (Nat.le_add_right _ _) hSw hw hB hD hBD ho
  · have hM := poolInit_own_mask (N := AtBad fun a ↦ a = Host.addrOf (k + n) ∨ a = Kraken.label! drainLabel) hr hbase hdf (Nat.le_add_right rt.budget 8) fun _ hS ↦ @PoolInitEnds.up (H.mask (AtBad fun a ↦ a = Host.addrOf (k + n) ∨ a = Kraken.label! drainLabel)) _ _ _ _ _ P.pool hS
    have hT := poolTied (mask_inst) runsBy_unmask (@PoolInitIn.hole (H.mask (AtBad fun a ↦ a = Host.addrOf (k + n) ∨ a = Kraken.label! drainLabel)) _ _ _ _ _ hM d) s
    exact fun σ T m hm ↦ run_standHost hB hD (hT σ T m hm)

/-- **A stretch of the build on one execution**: from a theorem at each host with what the stretch takes, `r` comes to its end, and each place before at the address of the cut is inside a dispatch. -/
private theorem stretch {e n i : Nat} {G : MachineState → Prop} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (K : RunCode k) (hkd : Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (L : LibraryAnswers rt rt.budget tb)
    (C : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdf : LibDf rt rt.budget tb off) (hS : rt.budget + 124488 ≤ S) (hSw : rt.budget + 51888 ≤ Sw) (hn : (n, e) ∈ [(118, 119), (1856, 1856), (2009, 2010), (2656, 2656)])
    (P : PassesNot (fun a ↦ a = Host.addrOf (k + n) ∨ a = Kraken.label! drainLabel) rt tb off)
    (T : ∀ H', World H H' e k rt S tb off d (ColdTiedOf (OrOff (PoolOwn r rt tb off) r) (holeRt rt d) (rt.budget + 8) tb off s) → Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) G (r i)) :
    ∃ j, i ≤ j ∧ G (r j) ∧ ∀ l, i ≤ l → l < j → (r l).pc = Host.addrOf (k + n) → InDispatch rt rt.budget Sw (tb + addrOf workerIdDtpoffLabel) off r i l :=
  first_outside hr hbase (T H (world_here hr hbase K C hdf hS hSw)) fun _ _ _ ho ↦ T _ (world_stand hr hbase K hkd L C hdf hS hSw hn P ho)

end

end

/-! ## Three stretches -/

@[expose] public section

/-- **Each of three cuts at its place with its claim**, one after the other from the place `i1`, or a stop `St`; each place before, from the last cut on, at the next cut's address is inside a dispatch (`In`). `W`: the claim at the first; `V`: at the second, given the first; `E`: at the third. -/
def OutCuts (r : Nat → MachineState) (A1 A2 A3 : Int64) (In : Nat → Nat → Prop) (St W : MachineState → Prop) (V E : MachineState → MachineState → Prop) (i1 : Nat) : Prop :=
  ∃ i2, i1 ≤ i2 ∧ (St (r i2) ∨ (r i2).pc = A1 ∧ W (r i2) ∧
    ∃ i3, i2 ≤ i3 ∧ (St (r i3) ∨ (r i3).pc = A2 ∧ V (r i2) (r i3) ∧
      ∃ i4, i3 ≤ i4 ∧ (St (r i4) ∨ (r i4).pc = A3 ∧ E (r i2) (r i4)) ∧
        ∀ l, i3 ≤ l → l < i4 → (r l).pc = A3 → In i3 l) ∧
      ∀ l, i2 ≤ l → l < i3 → (r l).pc = A2 → In i2 l) ∧
    ∀ l, i1 ≤ l → l < i2 → (r l).pc = A1 → In i1 l

end

public section

private theorem outCuts_of {r : Nat → MachineState} {i1 : Nat} {A1 A2 A3 : Int64} {In : Nat → Nat → Prop} {G St W X : MachineState → Prop} {V E E' Y : MachineState → MachineState → Prop}
    (h1 : ∃ j, i1 ≤ j ∧ (X (r j) ∨ G (r j)) ∧ ∀ l, i1 ≤ l → l < j → (r l).pc = A1 → In i1 l)
    (h2 : ∀ i, X (r i) → ∃ j, i ≤ j ∧ (G (r j) ∨ (r j).pc = A2 ∧ V (r i) (r j) ∧ Y (r i) (r j)) ∧ ∀ l, i ≤ l → l < j → (r l).pc = A2 → In i l)
    (h3 : ∀ i2 i, Y (r i2) (r i) → ∃ j, i ≤ j ∧ (G (r j) ∨ (r j).pc = A3 ∧ E' (r i2) (r j)) ∧ ∀ l, i ≤ l → l < j → (r l).pc = A3 → In i l)
    (stop : ∀ i, i1 ≤ i → G (r i) → St (r i)) (hX : ∀ s, X s → s.pc = A1 ∧ W s) (hE : ∀ s st, X s → st.pc = A3 → E' s st → E s st) : OutCuts r A1 A2 A3 In St W V E i1 := by
  obtain ⟨i2, p2, q2, n2⟩ := h1
  refine ⟨i2, p2, ?_, n2⟩
  rcases q2 with q2 | q2
  swap
  · exact .inl (stop _ p2 q2)
  obtain ⟨i3, p3, q3, n3⟩ := h2 _ q2
  refine .inr ⟨(hX _ q2).1, (hX _ q2).2, i3, p3, q3.imp (stop _ (Nat.le_trans p2 p3)) fun ⟨a1, a2, q3⟩ ↦ ⟨a1, a2, ?_⟩, n3⟩
  obtain ⟨i4, p4, q4, n4⟩ := h3 _ _ q3
  exact ⟨i4, p4, q4.imp (stop _ (Nat.le_trans p2 (Nat.le_trans p3 p4))) fun ⟨a1, a2⟩ ↦ ⟨a1, hE _ _ q2 a1 a2⟩, n4⟩



section
variable [H : Host] {rt : Runtime} {S Sw k kd : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} {r : Nat → MachineState} {i1 : Nat}

private theorem at1856 {c : Cx} {n : Nat} (hn : c.cd = n) {s : MachineState} (h : c.Cold1856 s ∨ c.Warm1856 s) : s.pc = Host.addrOf (n + 1856) := by
  subst hn
  rcases h with ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ <;> exact h.pc

private theorem warm_at1856 {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {s : MachineState} (h : Warm18 rt S k σ T pool wp tb sc a m s) : s.pc = Host.addrOf (k + 1856) := let ⟨_, h⟩ := h; h.pc

/-- **The build in one execution `r` that is at 118 at the place `i1`**: `r` comes to 1856, 2009 and 2656, each with its claim, or to a stop of the build, and each place before, from the last cut on, at the next cut's address is inside a dispatch (`InDispatch`).

`P`: the setup of `POOL` and the stub of `__tls_get_addr` pass neither the cut nor `drain`'s entry. Of `drain` the contract alone is a premise (in `C`). -/
theorem build_outside (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hs : r i1 = ⟨m, Host.addrOf (k + 118)⟩) (K : RunCode k) (hkd : Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd)
    (F : ProverAsm.Contract.Prove.Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (L : LibraryAnswers rt rt.budget tb) (C : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) tlsOff) (hdf : LibDf rt rt.budget tb tlsOff)
    (hSt : rt.budget + 124488 ≤ S) (hSw : rt.budget + 51888 ≤ Sw) (P : ∀ n ∈ [1856, 2009, 2656], PassesNot (fun a ↦ a = Host.addrOf (k + n) ∨ a = Kraken.label! drainLabel) rt tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    OutCuts r (Host.addrOf (k + 1856)) (Host.addrOf (k + 2009)) (Host.addrOf (k + 2656)) (InDispatch rt rt.budget Sw (tb + addrOf workerIdDtpoffLabel) tlsOff r) (BuildStopOf (OrOff (PoolOwn r rt tb tlsOff) r) rt k tb tlsOff m)
      (fun s ↦ ∃ σw, WindowAt rt S σ σw tb tlsOff a m s.data) (fun s e ↦ KsAt e.data.dmem (stateBase s.data) (keccakInputsOf a.blocks (shape a).n).toList) (fun s st ↦ RetainedCut rt S k σ M tb tlsOff x pi hold a m s.data st) i1 := by
  have B : ColdLibsDf rt S rt.budget (rt.budget + 51888) (max rt.budget 39656) rt.budget (rt.budget + 8) tb tlsOff := ColdLibsDf.of_contracts C hdf hSt hSw
  have hsp := F.spanBound
  have hlh := F.args.lanesHeld
  have hdi := F.dispatcher
  have go := fun {e n i : Nat} {G : MachineState → Prop} hn hP ↦ stretch (e := e) (n := n) (i := i) (G := G) (d := m.dmem) (s := ⟨m, Host.addrOf (k + 118)⟩) hr hbase K hkd L C hdf hSt hSw hn hP
  by_cases hu : PoolUninit m.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T m.dmem
  swap
  · -- from a start with a pool, or with one thread
    obtain ⟨T, pool, wp, sc, W, hwin, hend⟩ := warm_start_ends K F B hpow R hR hS hu
    have w := fun s (h : Warm18 rt S k σ T pool wp tb sc a m s) ↦ hwin (h.window W F.args.lanesHeld F.spanBound)
    have e1 := go (i := i1) (e := 1856) (G := fun s ↦ Warm18 rt S k σ T pool wp tb sc a m s ∨ FailStop s) (by simp) (P 1856 (by simp)) fun H' Q ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, cs1, a1, -⟩ := Q.codes
      rw [hs]
      exact warm_to1856 Q.same W hsp Q.libs c1 cs1 a1
    have e2 := fun (i : Nat) (h : Warm18 rt S k σ T pool wp tb sc a m (r i)) ↦ go (i := i) (e := 2010) (G := fun e ↦ FailStop e ∨ e.pc = Host.addrOf (k + 2009) ∧ KsAt e.data.dmem (windowBase (r i).data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧
        Warm20 rt S k σ T pool wp tb sc a m (r i) e) (by simp) (P 2009 (by simp)) fun H' Q ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, -, -, -⟩ := Q.codes
      exact warm_to2009 Q.same W hlh hsp Q.libs c1 h
    have e3 := fun (i2 i : Nat) (h : Warm20 rt S k σ T pool wp tb sc a m (r i2) (r i)) ↦ go (i := i) (e := 2656) (G := fun st ↦ FailStop st ∨ st.pc = Host.addrOf (k + 2656) ∧
        BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m st.data ∧ StackAt (stackQ (r i2).data) st.data) (by simp) (P 2656 (by simp)) fun H' Q ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, -, -, f1⟩ := Q.codes
      exact warm_to2656 Q.same W hlh hsp Q.libs c1 f1 h
    exact outCuts_of (G := FailStop) (Y := Warm20 rt S k σ T pool wp tb sc a m)
      (E' := fun s st ↦ BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m st.data ∧ StackAt (stackQ s.data) st.data) e1 e2 e3 (fun _ _ h ↦ .inl ⟨h.failure.1, h.2.2, h.failure.2⟩) (fun s h ↦ ⟨warm_at1856 h, (w s h).1⟩) fun s st h hpc ⟨h1, h2⟩ ↦ hend (w s h).2 hpc h1 h2
  -- from a start with no pool and two threads or more
  obtain ⟨hu, T, h2T, ht⟩ := hu
  rcases F.dispatch with ⟨T', line, hT, ht', hc, ho⟩ | ⟨T', pool, wp, sc, -, -, -, hready, -⟩
  swap
  · obtain rfl := topologyAt_unique ht hready.1.1
    exact absurd hu (ready_not_uninit hready h2T)
  obtain rfl := topologyAt_unique ht ht'
  have n1 := R.window.image_reads F hc.once ht h2T
  obtain ⟨Gs, hGs⟩ : ∃ G, G = ColdTiedOf (OrOff (PoolOwn r rt tb tlsOff) r) (holeRt rt m.dmem) (rt.budget + 8) tb tlsOff ⟨m, Host.addrOf (k + 118)⟩ := ⟨_, rfl⟩
  have hGf : ∀ e, FailStop e → Gs e := fun _ h ↦ hGs ▸ .inl (.inl h)
  have hst : ∀ i, i1 ≤ i → Gs (r i) → BuildStopOf (OrOff (PoolOwn r rt tb tlsOff) r) rt k tb tlsOff m (r i) := fun _ hi h ↦ by
    rw [hGs] at h
    exact (h.resolve_right fun hn ↦ hn (hs ▸ hr.runs hi)).imp (fun h ↦ ⟨h.failure.1, h.2.2, h.failure.2⟩) fun h ↦ ⟨hu, ⟨T, h2T, ht⟩, rt.budget + 8, B.pool, h⟩
  have go := fun {e n i : Nat} {G : MachineState → Prop} hn hP (X : ∀ H', @PoolUpAt H' (holeRt rt m.dmem) (rt.budget + 8) tb tlsOff (@Disp.PlAt H' tb tlsOff) Gs → ∀ (_ : World H H' e k rt S tb tlsOff m.dmem (ColdTiedOf (OrOff (PoolOwn r rt tb tlsOff) r) (holeRt rt m.dmem) (rt.budget + 8) tb tlsOff ⟨m, Host.addrOf (k + 118)⟩)),
      Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) G (r i)) ↦ go (e := e) (n := n) (i := i) (G := G) hn hP fun H' Q ↦ X H' (hGs ▸ @Disp.poolUpAt_placed H' _ _ _ _ _ Q.pool) Q
  clear hGs
  obtain ⟨W, hwin, hend⟩ := cold_start_ends Gs K F B hpow h2T hT ht hc ho R.link n1 (R.window.tables_reads F) (R.window.layout_taken F)
    (fun b hb h ↦ R.layout b hb (List.mem_append_right _ h)) R.image hR
  have Z : ColdStartAt T rt S σ tb tlsOff x.prog img steps a line m := ⟨W, F.link, n1, F.imageOffFrame, hc⟩
  obtain ⟨c, hcx⟩ : ∃ c, c = coldCxS Gs rt S (rt.budget + 8) tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m := ⟨_, rfl⟩
  have hX : ∀ s, c.Cold1856 s ∨ c.Warm1856 s → s.pc = Host.addrOf (k + 1856) := fun s h ↦ at1856 (c := c) (by rw [hcx]; rfl) h
  have w := fun s (h : c.Cold1856 s ∨ c.Warm1856 s) ↦ hwin (Cx.window_at (c := coldCxS Gs rt S (rt.budget + 8) tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m) W.hole_owned F.link F.imageOffFrame hc.hole_owned hlh (hcx ▸ h))
  have hV : ∀ s e, c.Lanes s e → KsAt e.dmem (stateBase s) (keccakInputsOf a.blocks (shape a).n).toList := fun _ _ h ↦ by rw [hcx] at h; exact h
  have e1 := go (i := i1) (e := 1856) (G := fun s ↦ (c.Cold1856 s ∨ c.Warm1856 s) ∨ Gs s) (by simp) (P 1856 (by simp)) fun H' hup Q ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, cs1, a1, -⟩ := Q.codes
    rw [hs, hcx]
    exact cold_to1856 (off := tlsOff) Q.same hGf hup Z hlh hsp hT hdi Q.libs c1 cs1 a1
  have e2 := fun (i : Nat) (h : c.Cold1856 (r i) ∨ c.Warm1856 (r i)) ↦ go (i := i) (e := 2010) (G := fun e ↦ Gs e ∨ e.pc = Host.addrOf (k + 2009) ∧ c.Lanes (r i).data e.data ∧ (c.Cold2009 (r i) e ∨ c.Warm2009 (r i) e)) (by simp) (P 2009 (by simp)) fun H' hup Q ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, cs1, -, -⟩ := Q.codes
    rw [hcx] at h ⊢
    exact cold_to2009 (off := tlsOff) Q.same hGf hup Z hlh hsp hT Q.libs c1 cs1 h
  have e3 := fun (i2 i : Nat) (h : c.Cold2009 (r i2) (r i) ∨ c.Warm2009 (r i2) (r i)) ↦ go (i := i) (e := 2656) (G := fun st ↦ Gs st ∨ st.pc = Host.addrOf (k + 2656) ∧ c.Ended (r i2).data st.data) (by simp) (P 2656 (by simp)) fun H' hup Q ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, cs1, -, f1⟩ := Q.codes
    rw [hcx] at h ⊢
    exact cold_to2656 (off := tlsOff) (s := r i2) Q.same hGf hup Z hlh hsp hT h2T Q.libs c1 cs1 f1 h
  have hE : ∀ s st, (c.Cold1856 s ∨ c.Warm1856 s) → st.pc = Host.addrOf (k + 2656) → c.Ended s.data st.data → RetainedCut rt S k σ M tb tlsOff x pi hold a m s.data st := fun s st h hpc h1 ↦ by
    rw [hcx] at h1
    exact hend (w s h).2 hpc h1
  exact outCuts_of (X := fun s ↦ c.Cold1856 s ∨ c.Warm1856 s) (Y := fun s e ↦ c.Cold2009 s e ∨ c.Warm2009 s e) (E' := fun s st ↦ c.Ended s.data st.data) e1
    (fun i h ↦ have ⟨j, g1, g2, g3⟩ := e2 i h; ⟨j, g1, g2.imp_right fun ⟨h1, h2, h3⟩ ↦ ⟨h1, hV _ _ h2, h3⟩, g3⟩) e3 hst (fun s h ↦ ⟨hX s h, (w s h).1⟩) hE

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.build_outside
