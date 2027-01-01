module

public import ProverAsm.Contract.Prove.Handoff.RetainedAll
public import ProverAsm.Contract.Prove.CutsMask
public import ProverX64V3Clmul.Execute.ExecOnce.CutsFirst
public import ProverX64V3Clmul.Runtime.BodyOff
import ProverAsm.Contract.Prove.ReadyNames
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverAsm.Heavy

/-!
# The build in one execution, with the first arrival at each cut (x86-64)

**`build_first`**: an execution `r` that is at 118 of `prove_execution` with the facts of `Entry` comes to 1856, to 2009 and to 2656, in this order, or a stop of the build comes before. Each cut is at the **first** place from the last one on that is at its address. So a run that is at a cut without its claim does not
meet this, whatever it does later.

Each stretch is taken at a host of its own, with data at its end (`cutHost`), where a run can not go on from there. The facts at the end are the same at each host (`CutsMask`), and the next stretch starts from them.

**Premises at the three hosts.** The code of the functions that the build calls is there too: none has an instruction at a cut (`calleesAt`; by their labels). The library's contracts are premises (`hB`): a call of the library does not come to the cut before it ends. They do not follow from those of the first host. For the setup of `POOL` the
ends are those of `r` itself, for its whole future (`poolInit_own_mask`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverX64V3Clmul.DispKit ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)
open ProverX64V3Clmul.Runtime (holeRt withHole)
open ProverX64V3Clmul.Prove (CpuProveExecution.code)

/-- The functions that the build runs, but the library's. -/
private def calleeBodies : List (List Directive) :=
  [ProverX64V3Clmul.Pool.Closure0Closure0.code, ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code, ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code, ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code, ProverX64V3Clmul.Keccak.WitnessXor.code, ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code, ProverX64V3Clmul.Witness.Closure5Closure2.code, ProverX64V3Clmul.Runtime.ReserveCore.code, ProverX64V3Clmul.Runtime.FinishGrowCore.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure0.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure05.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure03.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure04.code, ProverX64V3Clmul.Witness.SplitStackClosure1Closure02.code, ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code, ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code, ProverX64V3Clmul.Isa.RustcRustAlloc.code, ProverX64V3Clmul.Witness.TableFill.code, ProverX64V3Clmul.Witness.TableFill2.code, ProverX64V3Clmul.Witness.TableFill3.code, ProverX64V3Clmul.Witness.TableFill4.code, ProverX64V3Clmul.Witness.TableFill5.code, ProverX64V3Clmul.Witness.Closure0Closure22.code, ProverX64V3Clmul.Witness.Closure0Closure23.code, ProverX64V3Clmul.Witness.Closure2Closure2.code, ProverX64V3Clmul.Witness.Closure0Closure24.code, ProverX64V3Clmul.Witness.Closure0Closure2.code, ProverX64V3Clmul.Keccak.Keccak256KeccakF.code, ProverX64V3Clmul.Verifier.FieldClmul.code, ProverX64V3Clmul.Field.F64Inv.code, ProverX64V3Clmul.Field.Gf264Frobenius.code, ProverX64V3Clmul.Witness.TablePadding3.code, ProverX64V3Clmul.Witness.TablePadding4.code, ProverX64V3Clmul.Witness.TablePadding2.code, ProverX64V3Clmul.Witness.TablePadding5.code, ProverX64V3Clmul.Witness.TablePadding.code, ProverX64V3Clmul.Witness.TableNCommittedColumns5.code, ProverX64V3Clmul.Witness.TableNCommittedColumns.code, ProverX64V3Clmul.Witness.TableNCommittedColumns2.code, ProverX64V3Clmul.Witness.TableNCommittedColumns3.code, ProverX64V3Clmul.Witness.TableNCommittedColumns4.code]

private theorem callee_apart : (calleeBodies.all fun F ↦ apart F CpuProveExecution.code) = true := by decide +kernel

private theorem cut_sites : siteOk CpuProveExecution.code 1856 = true ∧ siteOk CpuProveExecution.code 2009 = true ∧ siteOk CpuProveExecution.code 2656 = true := by decide +kernel

public section

private theorem cut_inst [H : Host] {n : Nat} : @instLabelsOfHost (cutHost H n) = @instLabelsOfHost H := mask_inst

private theorem cut_start [H : Host] {n : Nat} : @WarmStartAt (cutHost H n) = @WarmStartAt H := warmStartAt_mask

private theorem cut_cold18 [H : Host] {n : Nat} : @Cx.Cold1856 (cutHost H n) = @Cx.Cold1856 H := cold1856_mask

private theorem cut_warm18 [H : Host] {n : Nat} : @Cx.Warm1856 (cutHost H n) = @Cx.Warm1856 H := warm1856_mask

private theorem cut_cold20 [H : Host] {n : Nat} : @Cx.Cold2009 (cutHost H n) = @Cx.Cold2009 H := cold2009_mask

private theorem cut_warm20 [H : Host] {n : Nat} : @Cx.Warm2009 (cutHost H n) = @Cx.Warm2009 H := warm2009_mask

private theorem cut_18 [H : Host] {n : Nat} : @Warm18 (cutHost H n) = @Warm18 H := warm18_mask

private theorem cut_20 [H : Host] {n : Nat} : @Warm20 (cutHost H n) = @Warm20 H := warm20_mask

/-- A run with its way; the host is found from the goal. -/
private theorem runs_to {H' : Host} {Q R G : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) Q s) (hR : ∀ s, R s → Q s) (hG : ∀ st, Q st → RunsBy Host.exe R s st → G st) : Eventually (step1 Host.exe) G s :=
  (eventually_runsBy hR h).mono fun st ⟨h1, h2⟩ ↦ hG st h1 h2

private theorem placed_cut [H : Host] {F : List Directive} {j k n : Nat} (hc : Placed CpuProveExecution.code k) (hs : siteOk CpuProveExecution.code n = true) (ha : apart F CpuProveExecution.code = true) (hp : Placed F j) : @Placed (cutHost H (k + n)) F j :=
  hp.mask fun q hq hz he ↦ off_site (offOk_mk ha hs (Nat.le_refl _)) hp hc ⟨q, hq, hz, Eq.symm he⟩

/-- **The code of the build's stretch that ends at the directive `n`, at the host with data there.** `hb`: `prove_execution` there. -/
theorem calleesAt {H H' : Host} {k n e : Nat} (hH : H' = cutHost H (k + n)) (hs : siteOk CpuProveExecution.code n = true) (K : @RunCode H k) (hb : PlacedBut e CpuProveExecution.code k) :
    ∃ kt kj kR kL kn kc km kr kf kb kl ka, BuildCodeBut e k kt kj kR kL kn kc km ∧ Callees1856 kr kf kb kl kn ∧ Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka ∧ S4.FillsCode := by
  have op : ∀ (i : Nat) {F : List Directive} {j : Nat}, calleeBodies[i]? = some F → @Placed H F j → Placed F j := fun i F j hi hp ↦ by
    exact hH ▸ @placed_cut H _ _ _ _ (@RunCode.main H _ K) hs (List.all_eq_true.1 callee_apart F (List.mem_of_getElem? hi)) hp
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, ⟨-, a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, ⟨s1, s2, s3, s4, s5⟩, b3, b4, b5⟩⟩ := @RunCode.build H _ K
  obtain ⟨ka, hka⟩ := @RunCode.alloc H _ K
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ⟨p0, p1, p2, p3, p4⟩, ⟨q0, q1, q2, q3, q4⟩⟩ := @RunCode.fills H _ K
  exact ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, ka, ⟨hb, op 0 rfl a1, op 1 rfl a2, op 2 rfl a3, op 3 rfl a4, op 4 rfl a5, op 5 rfl a6, op 6 rfl a7⟩,
    ⟨op 7 rfl b1, op 8 rfl b2, ⟨s1.imp fun _ ↦ op 9 rfl, s2.imp fun _ ↦ op 10 rfl, s3.imp fun _ ↦ op 11 rfl, s4.imp fun _ ↦ op 12 rfl, s5.imp fun _ ↦ op 13 rfl⟩, op 14 rfl b3, op 15 rfl b4, op 4 rfl b5⟩, op 16 rfl hka,
    ⟨c0.imp fun _ ↦ op 17 rfl, c1.imp fun _ ↦ op 18 rfl, c2.imp fun _ ↦ op 19 rfl, c3.imp fun _ ↦ op 20 rfl, c4.imp fun _ ↦ op 21 rfl, c5.imp fun _ ↦ op 22 rfl, c6.imp fun _ ↦ op 23 rfl, c7.imp fun _ ↦ op 24 rfl, c8.imp fun _ ↦ op 25 rfl, c9.imp fun _ ↦ op 26 rfl, c10.imp fun _ ↦ op 27 rfl, c11.imp fun _ ↦ op 28 rfl, c12.imp fun _ ↦ op 29 rfl, c13.imp fun _ ↦ op 30 rfl, ⟨p0.imp fun _ ↦ op 31 rfl, p1.imp fun _ ↦ op 32 rfl, p2.imp fun _ ↦ op 33 rfl, p3.imp fun _ ↦ op 34 rfl, p4.imp fun _ ↦ op 35 rfl⟩, ⟨q0.imp fun _ ↦ op 36 rfl, q1.imp fun _ ↦ op 37 rfl, q2.imp fun _ ↦ op 38 rfl, q3.imp fun _ ↦ op 39 rfl, q4.imp fun _ ↦ op 40 rfl⟩⟩⟩

/-- **The setup of `POOL` at a masked host**, its ends those in `Ep` that a run of the first host from `s` reaches. -/
theorem poolUp_mask {H H' : Host} {N : Nat → Prop} [DecidablePred N] (hH : H' = H.mask N) {Ep : MachineState → Prop} {rt : Runtime} {Si off : Nat} {tb : BitVec 64} (h : PoolInitIn Ep rt Si tb off) (s : MachineState) :
    PoolUpAt rt Si tb off (Disp.PlAt tb off) (@ColdTiedOf H Ep rt Si tb off s) := by
  have key : PoolInitIn (@ColdTiedOf H Ep rt Si tb off s) rt Si tb off := by
    subst hH
    unfold PoolInitIn CallOrStop at h ⊢
    rw [mask_inst] at h ⊢
    intro σ T m hm
    by_cases hr : Runs Host.exe s ⟨m, Kraken.label! poolInitLabel⟩
    · exact (runs_to (R := Returned (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt Si off σ T m m' σ' p wp) ∧ m'.df = false) m) (h σ T m hm) (fun _ h' ↦ .inl h') fun st h1 h2 ↦
        h1.imp_right fun hs ↦ .inl (.inr ⟨σ, T, hs, m, hm, hr, runsBy_unmask h2⟩))
    · exact .done _ (.inr (.inr hr))
  exact Disp.poolUpAt_placed key

end

@[expose] public section

/-- **The facts at 118 in a process with no pool**, `n` threads detected: the start, the image and the dispatcher's scratch. -/
def ColdStartAt [Host] (n : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs) (line : BitVec 64 × Nat) (m : MachineData) : Prop :=
  WarmStartAt (some n) rt S σ tb off prog img steps a 1 0#64 0#64 (coldScratch tb off line) m ∧ ImageLink proveImage tb ∧ RegionsApart (imageList tb) (buildReads proveBuildLoc m) ∧ ImageOffFrame S tb m ∧ ColdAt proveImage rt σ tb off line m

end

public section

private theorem cut_coldStart [H : Host] {n : Nat} : @ColdStartAt (cutHost H n) = @ColdStartAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  unfold ColdStartAt
  simp only [warmStartAt_mask]
  rw [mask_inst]

/-! ## The stretches with no pool at 118 -/

section
variable {H H' : Host} {rt : Runtime} {S Sr Sd S2 Sm Si off n cd : Nat} {σ : RtState} {tb : BitVec 64} {line : BitVec 64 × Nat} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {m : MachineData}
  {kt kj kR kL kn kc km kr kf kb kl ka : Nat} {G : MachineState → Prop} {s e : MachineState}

/-- **118 to 1856**: the first place at the address of 1856 has the cut's facts, with no pool or with one that the build set up, or a stop comes before it. -/
private theorem cold_first1856 (hH : H' = cutHost H (cd + 1856)) (hG : ∀ e, @FailStop (@instLabelsOfHost H) e → G e) (hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) G) (Z : @ColdStartAt H n rt S σ tb off prog κ img steps a line m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hn : n < 2 ^ 64) (hd : σ.tls 0 = tb) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hc : BuildCodeBut 1856 cd kt kj kR kL kn kc km) (hcs : Callees1856 kr kf kb kl kn)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) :
    @FirstAt H (· = @Host.addrOf H (cd + 1856)) (fun s ↦ (@Cx.Cold1856 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s ∨ @Cx.Warm1856 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s) ∨ G s)
      ⟨m, @Host.addrOf H (cd + 118)⟩ := by
  have hF : ∀ e, FailStop e → G e := by rw [hH, @cut_inst H _]; exact hG
  obtain ⟨W, hl, hr, hi, hco⟩ : ColdStartAt n rt S σ tb off prog img steps a line m := by rw [hH, @cut_coldStart H _]; exact Z
  have h := (coldCxS_env hF hup W hL hspan hl hr hi hco hn C hc hcs).to1856 (coldCxS_head hF C hd hpA hcs)
  subst hH
  simp only [cold1856_mask, warm1856_mask] at h
  rw [show @Host.addrOf (cutHost H (cd + 1856)) ((coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m).cd + 118) = @Host.addrOf H (cd + 118) from mask_addrOf _] at h
  exact (@firstAt_iff H _ _ _).2 h

/-- **1856 to 2009**: the first place at the address of 2009 has the steps' lanes, or a stop comes before it. -/
private theorem cold_first2009 (hH : H' = cutHost H (cd + 2009)) (hG : ∀ e, @FailStop (@instLabelsOfHost H) e → G e) (hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) G) (Z : @ColdStartAt H n rt S σ tb off prog κ img steps a line m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hn : n < 2 ^ 64) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hc : BuildCodeBut 2010 cd kt kj kR kL kn kc km) (hcs : Callees1856 kr kf kb kl kn)
    (h : @Cx.Cold1856 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s ∨ @Cx.Warm1856 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s) :
    @FirstAt H (· = @Host.addrOf H (cd + 2009)) (fun e ↦ G e ∨ e.pc = @Host.addrOf H (cd + 2009) ∧ (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m).Lanes s.data e.data ∧
      (@Cx.Cold2009 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s e ∨ @Cx.Warm2009 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s e)) s := by
  have hF : ∀ e, FailStop e → G e := by rw [hH, @cut_inst H _]; exact hG
  obtain ⟨W, hl, hr, hi, hco⟩ : ColdStartAt n rt S σ tb off prog img steps a line m := by rw [hH, @cut_coldStart H _]; exact Z
  have h := (coldCxS_env hF hup W hL hspan hl hr hi hco hn C hc hcs).to2009 (s := s) (by rw [hH, @cut_cold18 H _, @cut_warm18 H _]; exact h)
  subst hH
  simp only [cold2009_mask, warm2009_mask, mask_addrOf] at h
  exact (@firstAt_iff H _ _ _).2 h

/-- **2009 to 2656**: the first place at the address of 2656 has the build's result, or a stop comes before it. -/
private theorem cold_first2656 (hH : H' = cutHost H (cd + 2656)) (hG : ∀ e, @FailStop (@instLabelsOfHost H) e → G e) (hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) G) (Z : @ColdStartAt H n rt S σ tb off prog κ img steps a line m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hn : n < 2 ^ 64) (h2 : 2 ≤ n) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hc : BuildCodeBut 2656 cd kt kj kR kL kn kc km) (hcs : Callees1856 kr kf kb kl kn) (hfc : S4.FillsCode)
    (h : @Cx.Cold2009 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s e ∨ @Cx.Warm2009 H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s e) :
    @FirstAt H (· = @Host.addrOf H (cd + 2656)) (fun st ↦ G st ∨ st.pc = @Host.addrOf H (cd + 2656) ∧ @Cx.Ended H (coldCxS G rt S Si off n cd σ tb 0#64 0#64 line prog img steps a m) s.data st.data) e := by
  have hF : ∀ e, FailStop e → G e := by rw [hH, @cut_inst H _]; exact hG
  obtain ⟨W, hl, hr, hi, hco⟩ : ColdStartAt n rt S σ tb off prog img steps a line m := by rw [hH, @cut_coldStart H _]; exact Z
  have h := (coldCxS_env hF hup W hL hspan hl hr hi hco hn C hc hcs).to2656 (coldCxS_fills_named hup C hfc).1 (fun T p wp' sc ho ↦ C.fills hc.main hfc G m.dmem T p wp' sc ho) h2 (s := s) (e := e)
    (by rw [hH, @cut_cold20 H _, @cut_warm20 H _]; exact h)
  subst hH
  simp only [ended_mask, mask_addrOf] at h
  exact (@firstAt_iff H _ _ _).2 h

end

/-! ## The stretches from a start with a pool -/

section
variable {H H' : Host} {rt : Runtime} {S Sr Sd S2 Sm Si tlsOff T cd : Nat} {σ : RtState} {tb pool wp : BitVec 64} {sc : Scratches} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {m : MachineData}
  {kt kj kR kL kn kc km kr kf kb kl ka : Nat} {s e : MachineState}

private theorem warm_first1856 (hH : H' = cutHost H (cd + 1856)) (W : @WarmStart H rt S σ tb tlsOff prog κ img steps a T pool wp sc m) (hspan : a.run.span < 2 ^ 60) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hc : BuildCodeBut 1856 cd kt kj kR kL kn kc km) (hcs : Callees1856 kr kf kb kl kn) (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) :
    @FirstAt H (· = @Host.addrOf H (cd + 1856)) (fun s ↦ @Warm18 H rt S cd σ T pool wp tb sc a m s ∨ @FailStop (@instLabelsOfHost H) s) ⟨m, @Host.addrOf H (cd + 118)⟩ := by
  have W' : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m := by rw [hH]; unfold WarmStart; rw [@cut_start H _]; exact W
  have h := W'.to1856 hspan C hc hpA hcs
  subst hH
  simp only [warm18_mask, mask_addrOf] at h
  rw [mask_inst] at h
  exact (@firstAt_iff H _ _ _).2 h

private theorem warm_first2009 (hH : H' = cutHost H (cd + 2009)) (W : @WarmStart H rt S σ tb tlsOff prog κ img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hc : BuildCodeBut 2010 cd kt kj kR kL kn kc km) (h : @Warm18 H rt S cd σ T pool wp tb sc a m s) :
    @FirstAt H (· = @Host.addrOf H (cd + 2009)) (fun e ↦ @FailStop (@instLabelsOfHost H) e ∨ e.pc = @Host.addrOf H (cd + 2009) ∧ KsAt e.data.dmem (windowBase s.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧ @Warm20 H rt S cd σ T pool wp tb sc a m s e) s := by
  have W' : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m := by rw [hH]; unfold WarmStart; rw [@cut_start H _]; exact W
  have h := W'.to2009 hL hspan C hc (s := s) (by rw [hH, @cut_18 H _]; exact h)
  subst hH
  simp only [warm20_mask, mask_addrOf] at h
  rw [mask_inst] at h
  exact (@firstAt_iff H _ _ _).2 h

private theorem warm_first2656 (hH : H' = cutHost H (cd + 2656)) (W : @WarmStart H rt S σ tb tlsOff prog κ img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hc : BuildCodeBut 2656 cd kt kj kR kL kn kc km) (hfc : S4.FillsCode) (h : @Warm20 H rt S cd σ T pool wp tb sc a m s e) :
    @FirstAt H (· = @Host.addrOf H (cd + 2656)) (fun st ↦ @FailStop (@instLabelsOfHost H) st ∨ st.pc = @Host.addrOf H (cd + 2656) ∧
      @BuildPostTabs (@instLabelsOfHost H) rt S σ T pool wp (tb + @addrOf (@instLabelsOfHost H) workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m st.data ∧ StackAt (stackQ s.data) st.data) e := by
  have W' : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m := by rw [hH]; unfold WarmStart; rw [@cut_start H _]; exact W
  have h := W'.to2656 hL hspan C hc hfc (s := s) (e := e) (by rw [hH, @cut_20 H _]; exact h)
  subst hH
  simp only [mask_addrOf] at h
  rw [mask_inst] at h
  exact (@firstAt_iff H _ _ _).2 h

end

/-! ## One execution -/

section
variable [H : Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} {Ep : MachineState → Prop} {r : Nat → MachineState} {i1 : Nat}

private theorem at1856 {c : Cx} {n : Nat} (hn : c.cd = n) {s : MachineState} (h : c.Cold1856 s ∨ c.Warm1856 s) : s.pc = Host.addrOf (n + 1856) := by
  subst hn
  rcases h with ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ <;> exact h.pc

private theorem first_place_of {A : Int64} {P : MachineState → Prop} {i : Nat} {s : MachineState} (h : FirstAt (· = A) P s) (hr : Trace r) (hi : r i = s) : ∃ j, i ≤ j ∧ P (r j) ∧ ∀ l, i ≤ l → l < j → (r l).pc ≠ A := along_on h hr hi

private theorem warm_at1856 {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {s : MachineState} (h : Warm18 rt S k σ T pool wp tb sc a m s) : s.pc = Host.addrOf (k + 1856) := let ⟨_, h⟩ := h; h.pc

/-- **Each of three cuts at the first place at its address**, one after the other from the place `i1`, or a stop `St` with no place before it at the next cut. `W`: the claim at the first; `V`: at the second, given the first; `E`: at the third. -/
private def FirstCuts (r : Nat → MachineState) (A1 A2 A3 : Int64) (St W : MachineState → Prop) (V E : MachineState → MachineState → Prop) (i1 : Nat) : Prop :=
  ∃ i2, i1 ≤ i2 ∧ (St (r i2) ∨ (r i2).pc = A1 ∧ W (r i2) ∧
    ∃ i3, i2 ≤ i3 ∧ (St (r i3) ∨ (r i3).pc = A2 ∧ V (r i2) (r i3) ∧
      ∃ i4, i3 ≤ i4 ∧ (St (r i4) ∨ (r i4).pc = A3 ∧ E (r i2) (r i4)) ∧
        ∀ l, i3 ≤ l → l < i4 → (r l).pc ≠ A3) ∧
      ∀ l, i2 ≤ l → l < i3 → (r l).pc ≠ A2) ∧
    ∀ l, i1 ≤ l → l < i2 → (r l).pc ≠ A1

/-- The three stretches, one after the other on one execution. `X`, `Y`: what the next stretch takes at the first and at the second cut. -/
private theorem firstCuts_of {A1 A2 A3 : Int64} {G St W X : MachineState → Prop} {V E E' Y : MachineState → MachineState → Prop} {s : MachineState} (hr : Trace r) (hs : r i1 = s)
    (h1 : FirstAt (· = A1) (fun s ↦ X s ∨ G s) s) (h2 : ∀ s, X s → FirstAt (· = A2) (fun e ↦ G e ∨ e.pc = A2 ∧ V s e ∧ Y s e) s) (h3 : ∀ s e, Y s e → FirstAt (· = A3) (fun st ↦ G st ∨ st.pc = A3 ∧ E' s st) e)
    (stop : ∀ i, i1 ≤ i → G (r i) → St (r i)) (hX : ∀ s, X s → s.pc = A1 ∧ W s) (hE : ∀ s st, X s → st.pc = A3 → E' s st → E s st) : FirstCuts r A1 A2 A3 St W V E i1 := by
  obtain ⟨i2, p2, q2, n2⟩ := first_place_of h1 hr hs
  refine ⟨i2, p2, ?_, n2⟩
  rcases q2 with q2 | q2
  swap
  · exact .inl (stop _ p2 q2)
  obtain ⟨i3, p3, q3, n3⟩ := first_place_of (h2 _ q2) hr rfl
  refine .inr ⟨(hX _ q2).1, (hX _ q2).2, i3, p3, q3.imp (stop _ (Nat.le_trans p2 p3)) fun ⟨a1, a2, q3⟩ ↦ ⟨a1, a2, ?_⟩, n3⟩
  obtain ⟨i4, p4, q4, n4⟩ := first_place_of (h3 _ _ q3) hr rfl
  exact ⟨i4, p4, q4.imp (stop _ (Nat.le_trans p2 (Nat.le_trans p3 p4))) fun ⟨a1, a2⟩ ↦ ⟨a1, hE _ _ q2 a1 a2⟩, n4⟩

/-- The code at each of the three hosts. -/
private theorem cut_codes (K : RunCode k) :
    (∃ kt kj kR kL kn kc km kr kf kb kl ka, @BuildCodeBut (cutHost H (k + 1856)) 1856 k kt kj kR kL kn kc km ∧ @Callees1856 (cutHost H (k + 1856)) kr kf kb kl kn ∧ @Placed (cutHost H (k + 1856)) ProverX64V3Clmul.Isa.RustcRustAlloc.code ka ∧ @S4.FillsCode (cutHost H (k + 1856))) ∧
    (∃ kt kj kR kL kn kc km kr kf kb kl ka, @BuildCodeBut (cutHost H (k + 2009)) 2010 k kt kj kR kL kn kc km ∧ @Callees1856 (cutHost H (k + 2009)) kr kf kb kl kn ∧ @Placed (cutHost H (k + 2009)) ProverX64V3Clmul.Isa.RustcRustAlloc.code ka ∧ @S4.FillsCode (cutHost H (k + 2009))) ∧
    (∃ kt kj kR kL kn kc km kr kf kb kl ka, @BuildCodeBut (cutHost H (k + 2656)) 2656 k kt kj kR kL kn kc km ∧ @Callees1856 (cutHost H (k + 2656)) kr kf kb kl kn ∧ @Placed (cutHost H (k + 2656)) ProverX64V3Clmul.Isa.RustcRustAlloc.code ka ∧ @S4.FillsCode (cutHost H (k + 2656))) :=
  ⟨calleesAt rfl cut_sites.1 K ((@execution_cuts H (cutHost H (k + 1856)) k K.main).1 rfl), calleesAt rfl cut_sites.2.1 K ((@execution_cuts H (cutHost H (k + 2009)) k K.main).2.1 rfl),
    calleesAt rfl cut_sites.2.2 K ((@execution_cuts H (cutHost H (k + 2656)) k K.main).2.2 rfl)⟩

/-- From a start with a pool, or with one thread. -/
private theorem build_first_warm (hr : Trace r) (hs : r i1 = ⟨m, Host.addrOf (k + 118)⟩) (K : RunCode k) (F : ProverAsm.Contract.Prove.Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M)
    (hB : ∀ n ∈ [1856, 2009, 2656], @ColdLibsDf (cutHost H (k + n)) rt S Sr Sd S2 Sm Si tb tlsOff)
    (hu : ¬ (PoolUninit m.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T m.dmem)) :
    FirstCuts r (Host.addrOf (k + 1856)) (Host.addrOf (k + 2009)) (Host.addrOf (k + 2656)) (BuildStopOf Ep rt k tb tlsOff m) (fun s ↦ ∃ σw, WindowAt rt S σ σw tb tlsOff a m s.data)
      (fun s e ↦ KsAt e.data.dmem (stateBase s.data) (keccakInputsOf a.blocks (shape a).n).toList) (fun s st ↦ RetainedCut rt S k σ M tb tlsOff x pi hold a m s.data st) i1 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, cs1, a1, -⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, c2, -, -, -⟩, _, _, _, _, _, _, _, _, _, _, _, _, c3, -, -, f3⟩ := cut_codes K
  obtain ⟨T, pool, wp, sc, W, hwin, hend⟩ := warm_start_ends K F B hpow R hR hS hu
  have w := fun s (h : Warm18 rt S k σ T pool wp tb sc a m s) ↦ hwin (h.window W F.args.lanesHeld F.spanBound)
  exact firstCuts_of hr hs (warm_first1856 rfl W F.spanBound (hB 1856 (by simp)) c1 cs1 a1)
    (fun s h ↦ (warm_first2009 rfl W F.args.lanesHeld F.spanBound (hB 2009 (by simp)) c2 h).mono fun _ h ↦ h.imp_right fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩)
    (fun s e h ↦ warm_first2656 rfl W F.args.lanesHeld F.spanBound (hB 2656 (by simp)) c3 f3 h) (fun _ _ h ↦ .inl h.failure)
    (fun s h ↦ ⟨warm_at1856 h, (w s h).1⟩) fun s st h hpc ⟨h1, h2⟩ ↦ hend (w s h).2 hpc h1 h2

/-- From a start with no pool and two threads or more, where a call of the setup of `POOL` returns or is at a stop `G` at each of the three hosts. -/
private theorem cold_cuts {G : MachineState → Prop} (hr : Trace r) (hs : r i1 = ⟨m, Host.addrOf (k + 118)⟩) (K : RunCode k) (F : ProverAsm.Contract.Prove.Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hB : ∀ n ∈ [1856, 2009, 2656], @ColdLibsDf (cutHost H (k + n)) rt S Sr Sd S2 Sm Si tb tlsOff)
    (hG : ∀ e, FailStop e → G e) (hup : ∀ n ∈ [1856, 2009, 2656], @PoolUpAt (cutHost H (k + n)) (holeRt rt m.dmem) Si tb tlsOff (@Disp.PlAt (@instLabelsOfHost (cutHost H (k + n))) tb tlsOff) G)
    (hst : ∀ i, i1 ≤ i → G (r i) → BuildStopOf Ep rt k tb tlsOff m (r i))
    (hu : PoolUninit m.dmem) {T : Nat} (h2T : 2 ≤ T) (ht : TopologyAt T m.dmem) :
    FirstCuts r (Host.addrOf (k + 1856)) (Host.addrOf (k + 2009)) (Host.addrOf (k + 2656)) (BuildStopOf Ep rt k tb tlsOff m) (fun s ↦ ∃ σw, WindowAt rt S σ σw tb tlsOff a m s.data)
      (fun s e ↦ KsAt e.data.dmem (stateBase s.data) (keccakInputsOf a.blocks (shape a).n).toList) (fun s st ↦ RetainedCut rt S k σ M tb tlsOff x pi hold a m s.data st) i1 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, cs1, a1, -⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, c2, cs2, -, -⟩, _, _, _, _, _, _, _, _, _, _, _, _, c3, cs3, -, f3⟩ := cut_codes K
  rcases F.dispatch with ⟨T', line, hT, ht', hc, ho⟩ | ⟨T', pool, wp, sc, -, -, -, hready, -⟩
  swap
  · obtain rfl := topologyAt_unique ht hready.1.1
    exact absurd hu (ready_not_uninit hready h2T)
  obtain rfl := topologyAt_unique ht ht'
  have n1 := R.window.image_reads F hc.once ht h2T
  obtain ⟨W, hwin, hend⟩ := cold_start_ends G K F B hpow h2T hT ht hc ho R.link n1 (R.window.tables_reads F) (R.window.layout_taken F)
    (fun b hb h ↦ R.layout b hb (List.mem_append_right _ h)) R.image hR
  have Z : ColdStartAt T rt S σ tb tlsOff x.prog img steps a line m := ⟨W, F.link, n1, F.imageOffFrame, hc⟩
  have L := F.args.lanesHeld
  have w := fun s (h : (coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m).Cold1856 s ∨ (coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m).Warm1856 s) ↦ hwin (Cx.window_at (c := coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m) W.hole_owned F.link F.imageOffFrame hc.hole_owned L h)
  have hX : ∀ s, ((coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m).Cold1856 s ∨ (coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m).Warm1856 s) → s.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m s.data := fun s h ↦ ⟨at1856 (c := coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m) rfl h, (w s h).1⟩
  have e1 := cold_first1856 (off := tlsOff) rfl hG (hup 1856 (by simp)) Z L F.spanBound hT F.dispatcher (hB 1856 (by simp)) c1 cs1 a1
  have e2 := fun s h ↦ cold_first2009 (off := tlsOff) (s := s) rfl hG (hup 2009 (by simp)) Z L F.spanBound hT (hB 2009 (by simp)) c2 cs2 h
  have hV : ∀ s e, (coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m).Lanes s e → KsAt e.dmem (stateBase s) (keccakInputsOf a.blocks (shape a).n).toList := fun _ _ h ↦ h
  have e3 := fun s e h ↦ cold_first2656 (off := tlsOff) (s := s) (e := e) rfl hG (hup 2656 (by simp)) Z L F.spanBound hT h2T (hB 2656 (by simp)) c3 cs3 f3 h
  clear hB hup c1 c2 c3 cs1 cs2 cs3 a1 f3
  generalize coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m = c at *
  exact firstCuts_of (X := fun s ↦ c.Cold1856 s ∨ c.Warm1856 s) (Y := fun s e ↦ c.Cold2009 s e ∨ c.Warm2009 s e) (E' := fun s st ↦ c.Ended s.data st.data) hr hs e1
    (fun s h ↦ (e2 s h).mono fun _ h ↦ h.imp_right fun ⟨h1, h2, h3⟩ ↦ ⟨h1, hV _ _ h2, h3⟩) e3 hst hX fun s st h hpc h1 ↦ hend (w s h).2 hpc h1

/-- From a start with no pool and two threads or more. -/
private theorem build_first_cold (hr : Trace r) (hs : r i1 = ⟨m, Host.addrOf (k + 118)⟩) (K : RunCode k) (F : ProverAsm.Contract.Prove.Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hB : ∀ n ∈ [1856, 2009, 2656], @ColdLibsDf (cutHost H (k + n)) rt S Sr Sd S2 Sm Si tb tlsOff)
    (hE : PoolUninit m.dmem → ∀ n ∈ [1856, 2009, 2656], ∀ d, @PoolInitIn (cutHost H (k + n)) Ep (holeRt rt d) Si tb tlsOff)
    (hu : PoolUninit m.dmem) {T : Nat} (h2T : 2 ≤ T) (ht : TopologyAt T m.dmem) :
    FirstCuts r (Host.addrOf (k + 1856)) (Host.addrOf (k + 2009)) (Host.addrOf (k + 2656)) (BuildStopOf Ep rt k tb tlsOff m) (fun s ↦ ∃ σw, WindowAt rt S σ σw tb tlsOff a m s.data)
      (fun s e ↦ KsAt e.data.dmem (stateBase s.data) (keccakInputsOf a.blocks (shape a).n).toList) (fun s st ↦ RetainedCut rt S k σ M tb tlsOff x pi hold a m s.data st) i1 :=
  cold_cuts hr hs K F B hpow R hR hB (G := ColdTiedOf Ep (holeRt rt m.dmem) Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) (fun _ h ↦ .inl (.inl h))
    (fun n hn ↦ @poolUp_mask H (cutHost H (k + n)) _ _ rfl _ _ _ _ _ (hE hu n hn m.dmem) _)
    (fun _ hi h ↦ (h.resolve_right fun hn ↦ hn (hs ▸ hr.runs hi)).imp (·.failure) fun h ↦ ⟨hu, ⟨T, h2T, ht⟩, Si, B.pool, h⟩) hu h2T ht

/-- **The build in one execution `r` that is at 118 at the place `i1`, with the first arrival at each cut.** A stop: a failed allocation, or an end in `Ep` of the setup of `POOL` that a run from 118 calls (`BuildStopOf`). `hB`: the library's contracts at the host with data at each cut; `hE`: the ends of the setup of `POOL` there. -/
theorem build_first (hr : Trace r) (hs : r i1 = ⟨m, Host.addrOf (k + 118)⟩) (K : RunCode k) (F : ProverAsm.Contract.Prove.Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M)
    (hB : ∀ n ∈ [1856, 2009, 2656], @ColdLibsDf (cutHost H (k + n)) rt S Sr Sd S2 Sm Si tb tlsOff)
    (hE : PoolUninit m.dmem → ∀ n ∈ [1856, 2009, 2656], ∀ d, @PoolInitIn (cutHost H (k + n)) Ep (holeRt rt d) Si tb tlsOff) :
    ∃ i2, i1 ≤ i2 ∧ (BuildStopOf Ep rt k tb tlsOff m (r i2) ∨ (r i2).pc = Host.addrOf (k + 1856) ∧ (∃ σw, WindowAt rt S σ σw tb tlsOff a m (r i2).data) ∧
      ∃ i3, i2 ≤ i3 ∧ (BuildStopOf Ep rt k tb tlsOff m (r i3) ∨ (r i3).pc = Host.addrOf (k + 2009) ∧ KsAt (r i3).data.dmem (stateBase (r i2).data) (keccakInputsOf a.blocks (shape a).n).toList ∧
        ∃ i4, i3 ≤ i4 ∧ (BuildStopOf Ep rt k tb tlsOff m (r i4) ∨ (r i4).pc = Host.addrOf (k + 2656) ∧ RetainedCut rt S k σ M tb tlsOff x pi hold a m (r i2).data (r i4)) ∧
          ∀ l, i3 ≤ l → l < i4 → (r l).pc ≠ Host.addrOf (k + 2656)) ∧
        ∀ l, i2 ≤ l → l < i3 → (r l).pc ≠ Host.addrOf (k + 2009)) ∧
      ∀ l, i1 ≤ l → l < i2 → (r l).pc ≠ Host.addrOf (k + 1856) := by
  by_cases hu : PoolUninit m.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T m.dmem
  · obtain ⟨hu, T, h2, ht⟩ := hu
    exact build_first_cold hr hs K F B hpow R hR hB hE hu h2 ht
  · exact build_first_warm hr hs K F B hpow R hR hS hB hu

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.build_first
