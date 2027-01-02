module

public import ProverAsm.Whir.Rec.Zero.LiftRings
public import ProverAsm.Whir.Rec.Zero.BlocksJob
public import ProverAsm.Whir.Rec.Zero.LayLanes
public import ProverAsm.Whir.Rec.Zero.Drops
import ProverAsm.Heavy

/-!
# The lift of level `0` as one run (x86-64)

`lift_zero`: from directive 1128 (`AtLift`) to 2123 (`AtSetup`): the weights of the basis are lifted onto a lane, the lanes' folding is made, what is no longer needed is freed. The run reaches the setup of the levels, or it ends at a refused allocation.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.DropGlue ProverX64V3Clmul.DropGlue.Fields
open ProverX64V3Clmul.Runtime (SpecOrAbort)
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost)
open ProverX64V3Clmul.Mle.EqTabSer (EqTableSerialSpec)

@[expose] public section

/-- **The callees of the lift**: their specifications, for `Sr` bytes of stack in the runtime, `Se` and `Sc` in the tables of `eq`, `Sd` in a drain of a job, and where the code of the jobs' bodies and of `BitFold::new` is. -/
structure LiftSpecs [Host] (rt : Runtime) (S Sr Ss Se Sc Sd : Nat) (cell : BitVec 64) (sc : Scratches) (kb k1 k2 k3 : Nat) : Prop where
  foldNew : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb
  patterns : Placed ProverX64V3Clmul.Whir.BasisTermsClosure03.code k3
  blocks : Placed ProverX64V3Clmul.Whir.BasisTermsClosure02.code k2
  lanes : Placed ProverX64V3Clmul.Whir.Closure1Closure0Closure0.code k1
  alloc : RustAllocSpec rt Sr
  malloc : MallocSpec rt Sr
  free : FreeSpec rt Sr
  memset : MemsetSpec rt Sr
  memcpy : MemcpySpec rt Sr
  mem : MemSpecs rt rt.budget
  serial : EqTableSerialSpec rt Ss
  table : ∀ X S σ lines D r, SpecOrAbort (Kraken.label! eqTableL) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)
  ringFold : ringFolds.Spec rt Sr
  drop : ProverX64V3Clmul.DropGlue.Fields.TermsDropSpecH rt (Sr + 104)
  drain : DrainSpecMachine rt Sd cell sc.off
  budget : rt.budget ≤ Sd + drainFrame
  frames : 104 ≤ Sd ∧ ProverX64V3Clmul.Whir.BasisTerms.frame + rt.budget ≤ Sd ∧ ProverX64V3Clmul.Whir.FoldLanes.frame + rt.budget ≤ Sd
  stack : 152 ≤ Ss ∧ 160 ≤ Sc ∧ ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor 6 Sc ≤ Se
  room : Sr + 104 + (recFrame + 8) ≤ S ∧ ProverX64V3Clmul.BitFold.newStack Sr + (recFrame + 8) ≤ S ∧ Ss + 64 + (recFrame + 8) ≤ S ∧ Se + (recFrame + 8) ≤ S ∧ Sd + drainFrame + 8 + recFrame ≤ S

end

public section

variable [Host] {rt : Runtime} {S Sr Ss Se Sc Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k kb k1 k2 k3 threads : Nat} {st s0 : MachineState} {level : Whir.Level} {before : ProverAsm.Model.Whir.Recursive.LevelState} {cs : List (Tree × Nat)}

/-- **From directive 1128 to 2123.** -/
theorem lift_zero (hp : Placed recCode k) (hs : LiftSpecs rt S Sr Ss Se Sc Sd cell sc kb k1 k2 k3) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : RecShape a)
    (h : AtLift rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads st.data) (hpc : st.pc = Host.addrOf (k + 1128)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2123) ∧ (∃ σ2 own, AtSetup rt S σ T pool wp tb cell sc a m0 σ2 own level before (zeroState a threads cs) st'.data) ∧ Reaches s0 st') ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨f1, f2, f3⟩ := hs.frames
  obtain ⟨q1, q2, q3⟩ := hs.stack
  obtain ⟨t1, t2, t3, t4, t5⟩ := hs.room
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  refine lift_rings hp hs.foldNew hs.alloc hs.malloc hs.free hs.memset hs.memcpy hs.serial hSr t2 t3 q1 hE hI htb hsh h hpc hr (fun _ hx ↦ .inr hx) fun s1 σ1 h1 pc1 r1 ↦ ?_
  refine (lay_patterns hp hs.alloc hSr hE hI htb hsh.1 h1 pc1 r1).bind fun s2 hx ↦ hx.elim (fun ⟨pc2, ⟨σ2, h2⟩, r2⟩ ↦ ?_) fun hx ↦ .done _ (.inr hx)
  refine (patterns_job hp hs.patterns hs.drain hs.budget hs.mem f1 t5 hE hI htb hsh.1 h2 pc2 r2).bind fun s3 ⟨pc3, ⟨σ3, l3, h3⟩, r3⟩ ↦ ?_
  refine (lay_blocks hp hs.malloc hSr hE hI htb hsh.1 h3 pc3 r3).bind fun s4 hx ↦ hx.elim (fun ⟨pc4, ⟨σ4, w, h4⟩, r4⟩ ↦ ?_) fun hx ↦ .done _ (.inr hx)
  refine (blocks_job hp hs.blocks hs.drain hs.budget hs.mem f2 t5 hE hI htb hsh h4 pc4 r4).bind fun s5 ⟨pc5, ⟨σ5, l5, h5⟩, r5⟩ ↦ ?_
  refine (lifted_folding hp hs.alloc hs.free hs.ringFold hSr hs.table t4 q2 q3 hE hI htb hsh.1 h5 pc5 r5).bind fun s6 hx ↦ hx.elim (fun ⟨pc6, ⟨σ6, l6, v, h6⟩, a6, r6⟩ ↦ ?_) fun hx ↦ .done _ (.inr hx)
  refine (folded_job hp hs.lanes hs.drain hs.budget hs.mem f3 t5 hE hI htb hsh.1 h6 a6 pc6 r6).bind fun s7 ⟨pc7, ⟨σ7, l7, h7⟩, b7, r7⟩ ↦ ?_
  exact (drops_zero hp hs.free hs.drop t1 hE hI htb hsh.1 h7 b7 pc7 r7).mono fun s8 ⟨pc8, ⟨σ8, own, h8⟩, r8⟩ ↦ .inl ⟨pc8, ⟨σ8, own, h8⟩, r8⟩

#guard_axioms lift_zero

end

end ProverAsm.Whir.Rec.Zero
