import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.WalkSerial
import ProverAsm.Heavy

/-!
# C6.16: the serial walk at the KECCAK handler

`segments::run` calls `walk::<Mem>` for the second plan of the loop's block (`kPlan`): one `KECCAK`, with no hint. The walk comes to the handler. No step on this way can fail: the cache of the powers covers the
frame's start.

- `again_k`: a memory where the call starts again for this plan;
- `serial_keccak`: the run to the handler;
- **`serial_keccak_met`**: all premises of the serial half of `OpHandlers`, the tag 5, hold together at that state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (Op)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun.Top (EnvW)
open Cells1216 (wf)

/-- The second plan's op. -/
abbrev kOp : Op := .keccak #v[0, 1, 2, 3] 4 5 6 7 #v[8, 9] ⟨⟨false, false, false, false, true, none⟩, rfl⟩

/-- A program with a `KECCAK`. -/
def kProg : LeanVM.Semantics.LeanIsaProgram := ⟨0, Nat.zero_le _, fun _ ↦ .keccak (fun _ ↦ 1) 1 1 1 1 (fun _ ↦ 1) ⟨⟨false, false, false, false, true, none⟩, rfl⟩⟩

theorem kIns : InsMatch kPlan kProg := fun i hi ↦ by
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  exact trivial

section
variable [Host] {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw : Nat} {σ : RtState} {xb : List Region} {d : DataMem}

/-- **The call for the second plan**: its program in the interpreter's memory, and the frame's words 0. -/
theorem again_k (R : Real c tls off Sw) (E : EntryOf c σ xb d) : ∃ d', AgainOk c (EnvW c) theKit kpl kPlan kProg (St 0) [] σ xb [(pl, 2128)] objB d' ∧ Has d' (c.R, 2440, wf fun _ ↦ 0) := by
  obtain ⟨so1, hb1, -, -⟩ := puts (lb := newPuts) (lo := objPuts c (kpl + 80#64)) E.ok.so R.layout (List.pairwise_append.1 R.start.disj.2).1
    (fun e he ↦ List.mem_append_left _ (E.blocks _ (newPuts_reg ▸ List.mem_map_of_mem he))) (newPuts_reg ▸ newB_nodup) rfl
  obtain ⟨d', so, hb, -, hw⟩ := frame_puts R so1 E.blocks hb1 fun _ ↦ 0
  refine ⟨d', again_at R so E.blocks hb ⟨kH, kPlan_of (hb _ (by simp [newPuts])) _, rfl⟩ kWF kIns (fun _ _ _ h ↦ (nomatch h)) (Nat.le_refl _) rfl fun q hq ↦ ?_, hw⟩
  unfold InRange at hq ⊢
  bv_omega

/-- **The walk comes to the KECCAK handler**, and to no stop before it. -/
theorem serial_keccak {k : Nat} (hp : NativeRustcX64.Placed ExecuteMem.code k) {m : MachineData} {rt : Runtime} {S : Nat} {tb : Option GPowHdr}
    (P : WalkMemPre theKit rt S σ kPlan kProg (St 0) [] .never objB tb m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + jtTarget 2 5) ∧ ∃ (x : WalkMem.Ctx) (s : LS) (L : Nat), x.K = theKit ∧ x.rt = rt ∧ x.S = S ∧ s.r.streams = #[⟨some ents, 0⟩] ∧
      OpPre x s L kOp st.data) ⟨m, Host.addrOf k⟩ := by
  have hin : WalkIn .never (St 0) := ⟨nofun, sizes0⟩
  refine (entry_goes hp babyBlocksPos hin P).bind fun st1 h1 ↦ ?_
  obtain ⟨ph, s, hpc, hx, hI⟩ := h1
  obtain ⟨hm, hr, hks⟩ : s.mem = (St 0).1 ∧ s.r = (St 0).2.1 ∧ s.ks = (St 0).2.2 := ⟨congrArg (·.1) hx, congrArg (·.2.1) hx, congrArg (·.2.2) hx⟩
  refine (head_never hp rfl hpc hI rfl (by rw [hr]; rfl) (by rw [hr]; decide)).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨-, -, l, -, -, -, -, hl, -⟩ | ⟨-, h2⟩
  · cases hl
  refine disp_to hp babyBlocksPos h2 (fun st3 h3 ↦ ?_) fun s1 h3 h4 ↦ ?_
  · obtain ⟨s', m1, r1, op, -, hf, hop, hs, -, -, hP, -, hpc3⟩ := h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (show Except.ok (s.mem, s.r) = .ok (m1, r1) from hf))
    rw [show s.r.pc = 0 by rw [hr]; rfl] at hop
    obtain rfl : kOp = op := hop
    exact ⟨hpc3, _, s', _, rfl, rfl, rfl, by rw [show s'.r = _ from congrArg Prod.snd hs, hr]; rfl, hP⟩
  · obtain ⟨e1, -⟩ := Prod.mk.inj (Except.ok.inj (show Except.ok (s.mem, s.r) = .ok (s1.mem, s1.r) from h3))
    rw [← e1, hm, hr, ProverAsm.Model.Hints.stride_eq] at h4
    exact absurd (Nat.lt_of_lt_of_le T0_strides h4) (by show ¬ 1025 < max (0 + 2) (F 0) / 64; decide)

end

/-- **All premises of the serial half of `OpHandlers` hold together** for a `KECCAK` (the tag 5): a state at the handler, which the walk reaches from its call, with the library and the code. -/
theorem serial_keccak_met : ∃ (_ : Host) (rt : Runtime) (S k : Nat) (m0 : MachineData) (t : Nat → MachineState) (j : Nat) (x : WalkMem.Ctx) (s : LS) (L : Nat),
    Deployment.C6.Target.WalkLib rt S ∧ NativeRustcX64.Placed ExecuteMem.code k ∧ ProverX64V3Clmul.DispKit.Trace t ∧ t 0 = ⟨m0, Host.addrOf k⟩ ∧ (t j).pc = Host.addrOf (k + jtTarget 2 5) ∧
      x.K = theKit ∧ x.rt = rt ∧ x.S = S ∧ opTag kOp = 5 ∧ OpPre x s L kOp (t j).data := by
  obtain ⟨_, c, tls, off, Sw, P, l, R, -, S0⟩ := real_exists
  obtain ⟨σ, xb, d0, E, -, -⟩ := entry_of R (warm_carried R.layout) S0
  obtain ⟨d, A, hw⟩ := again_k R E
  obtain ⟨k, hk⟩ := R.walkLib.code.walk
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ absurd h (R.noLib _)) ⟨walkMachine (again c (EnvW c) theKit kpl kPlan kProg (St 0) [] σ objB d) d, Host.addrOf k⟩
  obtain ⟨j, -, hpc, x, s, L, a1, a2, a3, -, a5⟩ := (serial_keccak hk (serial_pre R A hw)).along_trace ht (by rw [h0]; exact R.base) h0
  exact ⟨_, c.rt, c.S, k, _, t, j, x, s, L, R.walkLib, hk, ht, h0, hpc, a1, a2, a3, rfl, a5⟩

#guard_axioms serial_keccak_met

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
