module

public import ProverAsm.Layout.X64.Build.D3.Warm
public import ProverAsm.Layout.X64.Build.Disp.NewPoolOf

/-!
# From S2's end to S4's start in a process with no pool (x86-64)

`first_2009` joins the parts: the build with no pool goes from 1038 to S4's start (2009) on its own thread (`Lone3`),
or to a stop, or
the first dispatch, of the pad tail (D2) or of `run` (D3), sets the pool up and the build goes on with it to 2009. Then
S4's facts
(`JoinedAt`) are from the start that has the pool (`NewPool`).
-/

namespace ProverAsm.Layout.X64.Build.D3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.S3
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **S4's start with the pool that the build set up**, at `e`: S3's and D3's facts from the start `m1` that has it.
`d` and `e0` are the
states at the test of `POOL` and after the setup. -/
def First [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (n off : Nat) (tb : BitVec 64) (line : BitVec 64 × Nat)
    (a : BuildArgs) (k : Nat)
    (m0 : MachineData) (e : MachineState) : Prop :=
  ∃ σ σ' p wp m1 d e0 g s, NewPool rt (weakRt rt σ'.tls σ'.thr) S σ0 (movedRt σ0 σ σ' [lineBlock line] (lineBlock line))
      σ σ' n p wp
      (tb + addrOf workerIdDtpoffLabel) tb
      (setUpScratches σ' off line) a k m0 m1 d e0 ∧
    JoinedAt none rt S (movedRt σ0 σ σ' [lineBlock line] (lineBlock line)) n p wp (tb + addrOf workerIdDtpoffLabel)
        (setUpScratches σ' off line) a k tb m1 g s e

end

public section

variable [Host] {rt : Runtime} {S Si off n k : Nat} {σ0 : RtState} {pool wp0 tb : BitVec 64} {line : BitVec 64 × Nat}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {m0 : MachineData}
  {g : Nat → BitVec 64} {s : MachineState}

/-- **From S2's end (1038) to S4's start (2009) with no pool at the start.** -/
theorem first_2009 {Gs : MachineState → Prop} {Stp : MachineState → Prop} [hst : StopOk Stp
    (onFoot a m0)] {Sr kt kR kL kLin S1 S2 Sd : Nat}
    (hp : Placed code k)
    (hpT : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kt)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (hup : PoolUpAt rt Si tb off (Disp.PlAt tb off) Gs)
    (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
    (hi : ImageOffFrame S tb m0) (hc : ColdAt proveImage rt σ0 tb off line m0)
    (hL : (onFoot a m0).LanesHeld) (hlt : n < 2 ^ 64) (h8 : 8 ≤ Si)
    (hSi : Si + 8 ≤ S) (hSr : Sr + 8 ≤ S) (hms : MemsetSpec rt Sr) (hbl : BlockLanesS Stp rt Sr)
    (hd1 : DrainSpecMachine rt S1 (tb + addrOf workerIdDtpoffLabel) off) (hb1 : rt.budget + 48 ≤ S1)
    (hS1 : S1 + drainFrame + 8 ≤ S) (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt tb)
    (hA : AtB k σ0 1 (coldScratch tb off line) (onFoot a m0) (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PEAt (some n) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line) (onFoot a m0) k tb
        (tb + addrOf inTaskDtpoffLabel) m0) g s) :
    Eventually (step1 Host.exe) (fun e ↦ Stp e ∨
      (∃ g s, Lone3 rt S σ0 n pool wp0 (tb + addrOf workerIdDtpoffLabel) tb off line (onFoot a m0) k m0 g s e) ∨
      Gs e ∨ First rt S σ0 n off tb line (onFoot a m0) k m0 e) s := by
  have h := F.buildPre
  refine Eventually.bind (cold_2009 hp hpR hpL hpLin hup hl hi hc h hL hlt h8 hSi hSr hms hbl hbud hS2 hSd hlin hd Lo
      hA)
    fun e he ↦ ?_
  rcases he with he | he | he | ⟨hpc, hn, g1, d, σ, m, σ', p, wp', h0, hT, E⟩ | ⟨g1, s1, hpc, d, L, σ, m, σ', p, wp',
      hF, hT, E⟩
  · exact .done _ (.inl he)
  · exact .done _ (.inr (.inl he))
  · exact .done _ (.inr (.inr (.inl he)))
  · obtain ⟨m1, N, -⟩ := newPool (k := k) F hl hreads hc (hT.p.past.toPast h) E hn (by omega) hSi
    have Lo1 : LoneLib rt ((setUpScratches σ' off line).tbs 0) := by
      rw [show (setUpScratches σ' off line).tbs 0 = tb from E.up.main]
      exact Lo
    exact (warm_2009 (Stp := Stp) hp hpT hpR hpL hpLin N rfl hL hT h0 hpc hSr hbl hd1 hb1 hS1 hd hbud hS2 hSd hlin
        Lo1).mono
      fun st hy ↦ hy.imp_right fun ⟨g2, s2, hj⟩ ↦ .inr (.inr ⟨σ, σ', p, wp', m1, _, _, g2, s2, N, hj⟩)
  · obtain ⟨hpd, hn, perf, eff, hTT, H, P, -⟩ := hT
    obtain ⟨m1, N, -⟩ := newPool (k := k) F hl hreads hc (P.toPast h) E hn (by omega) hSi
    exact (d3_warm hp hpR hpL hpLin N rfl h hL hF hTT H hpc hd hbud hS2 hSd hlin).mono fun st hy ↦
      hy.imp (fun h ↦ hst.fail _ (ProverAsm.Witness.X64.Tramp.Run.runCalls_fail h)) fun ⟨s2, hj⟩ ↦ .inr (.inr ⟨σ, σ', p, wp', m1, _, _, g1, s2, N, hj⟩)

end

#guard_axioms first_2009

end ProverAsm.Layout.X64.Build.D3
