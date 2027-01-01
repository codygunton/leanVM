module

public import ProverAsm.Contract.Prove.WarmReturn
public import ProverAsm.Layout.X64.Build.S4.Fills
import ProverAsm.Heavy

/-!
# The build from 118 to 2656 for a pool that is set up, with the table fills

`WarmStart.build`: `WarmStart.nested` with the fills of the placed tables (`fills_run_of`). Its premises are the start,
the placed code, the contracts of
the library and of the pool's drain, and the stack. The only stop is a failed allocation (`FailStop`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
  ProverAsm.Layout.X64.Build.S3
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM
open ProverX64V3Clmul.Runtime (holeRt withHole)

public section

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m : MachineData} {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

omit [Host] in
/-- The stacks of the fills' claims, `B` the library's budget: the KECCAK claim's is the largest. -/
theorem fill_claims {B Sd : Nat} (h : B + 51608 ≤ Sd) (hs : 51888 ≤ Sd) :
    FillTramp.Set.O.fsz + 56 + B + 16 ≤ Sd ∧ FillTramp.Deref.O.fsz + 56 + B + 16 ≤ Sd ∧
      FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + B + 16 ≤ Sd ∧ FillTramp.Arith.O.fsz + 56 + B +
          16 ≤ Sd ∧
      B + 8 + 51600 ≤ Sd ∧ ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd ∧ 56 + 51600 ≤ Sd := by
  have key : ∀ x : Nat, x ≤ 51592 → x + B + 16 ≤ Sd := fun x hx ↦ by omega
  have key2 : ∀ x : Nat, x ≤ 280 → x + 8 + 51600 ≤ Sd := fun x hx ↦ by omega
  have key3 : ∀ x y : Nat, x + y = 51608 → B + x + y ≤ Sd := fun x y hx ↦ by omega
  exact ⟨key (FillTramp.Set.O.fsz + 56) (by decide), key (FillTramp.Deref.O.fsz + 56) (by decide),
    key (FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8)) (by decide), key (FillTramp.Arith.O.fsz + 56)
        (by decide),
    key3 8 51600 (by decide), key2 ProverAsm.Statement.Keccak.keccakFStack (by decide), Nat.le_trans (by decide) hs⟩

/-- **118 to 2656 for a warm start, with the table fills and the cuts at 1856, 2009 and 2624.** `hfb`, `hfs`: the stack
of a claim of the KECCAK fill, the
largest of the fills' claims. `hfd`, `hfl`: the KECCAK fill's frame above the drain and above a call of the library. -/
theorem WarmStart.build (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hL : a.LanesHeld)
    (hspan : a.run.span < 2 ^ 60)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hc : Callees1856 kr kf kb kl kn)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km) (hfc : S4.FillsCode)
    (hpad : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S) (hmal : MallocSpec rt Sr)
    (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hpos : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hms : MemsetSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) tlsOff) (hbud : rt.budget ≤ S2)
    (hS2 : S2 + 2728 ≤ Sd) (hSm : Sm + 488 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0))
    (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hmem : MemSpecs rt rt.budget)
    (hfb : rt.budget + 51608 ≤ Sd) (hfs : 51888 ≤ Sd) (hfd : 72464 + Sd + drainFrame + 8 ≤ S)
    (hfl : Sr + 72464 + 8 ≤ S) :
    Eventually (step1 Host.exe) (fun cut ↦ FailStop cut ∨ (cut.pc = Host.addrOf (cd + 1856) ∧
      (∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m cut.data) ∧
      Eventually (step1 Host.exe) (fun joined ↦ FailStop joined ∨ (joined.pc = Host.addrOf (cd + 2009) ∧
        KsAt joined.data.dmem (windowBase cut.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧
        Eventually (step1 Host.exe) (fun mid ↦ FailStop mid ∨ (mid.pc = Host.addrOf (cd + 2624) ∧
          Exec2624 rt S a (stackQ cut.data) mid.data ∧
          Eventually (step1 Host.exe) (fun stop ↦ stop.pc = Host.addrOf (cd + 2656) ∧
            BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m
              stop.data ∧ StackAt (stackQ cut.data) stop.data) mid)) joined)) cut))
      ⟨m, Host.addrOf (cd + 118)⟩ := by
  have e6 : drainFrame = 128 := rfl
  refine F.nested (S2 := S2) (Sm := Sm) hL hspan hp hpT hpJ hpA hc hpR hpL hpC hpM hpad hmal hcal hre hpos hfree hms
      htls
      hplt hd hbud hS2 (by omega)
    (by omega) hSm hlin Lo hcpy hcpyM fun d0 ↦ ?_
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill_claims (B := (holeRt rt d0).budget) (Sd := Sd) hfb hfs
  exact S4.fills_run_of hp hfc FailStop (rt := holeRt rt d0) (Sr := Sr) (Sc := Sr) (Sd := Sd) (Sf := S - 8) (by omega)
      (by omega) (by omega) (by omega)
    b1 b2 b3 b4 b5 b6 b7
    (ProverX64V3Clmul.Runtime.free_hole hfree) (ProverX64V3Clmul.Runtime.calloc_hole hcal) (ProverX64V3Clmul.Runtime.memcpy_hole hcpy)
    (ProverX64V3Clmul.Runtime.tls_get_addr_hole htls) hplt
    (hmem.of_inv fun _ d ⟨σ0, e, h1, _⟩ ↦ ⟨σ0, d, h1, fun q hq ↦ ⟨by rw [e]; exact .inl hq, rfl⟩⟩)
    (by rw [F.offEq]; exact ProverX64V3Clmul.Runtime.drainSpec_hole hd)

end

#guard_axioms WarmStart.build

end ProverAsm.Contract.Prove.EntryImage
