import ProverX64V3Clmul.Runtime.Witness.Joint.C5Start
import ProverX64V3Clmul.Runtime.Witness.Joint.PreC2C3
import ProverAsm.Contract.Prove.TranscriptSizes
import Spec.LeanIsa
import Spec.Verifier.Lib

/-!
# C3.02 with two threads: the premises hold together

On a host whose library is code; beside the real program: with the library step.

`c302_two`: for every program and public input, the premises of `Deployment.C3.C302InitAnnounce` (`drafts/targets/C3.lean`)
hold together at one state `mI` on `hostS` (`Joint/Host.lean`), with the runtime `wrt 64` at `sT`, in which the pool has two
threads: worker `1` is named (`sT.tls 1 ≠ 0`) and the pool of `T = 2` is ready (`PoolReady`, `TwoState.pool_readyT`).

- the placements of `prove_execution`, `duplex`, `do_reserve_and_handle` and `finish_grow` (`placedS_*`);
- `MallocSpec (wrt 64) 64` and `ReallocSpec (wrt 64) 64`: the model library's, whose code is the host's (`contracts_joint`);
- `S = 65536`, `Sr = 64`;
- `StartPre` at the program's IV and the public input's digest: `mI` is RSP `0x20100000`, RBP `0x20002F48` (so the IV is at
  `0x20003000`) and R9 `0x20004000`, its memory `TwoState.dT` with the IV's 32 bytes and the public input's 48 bytes stored;
- `ProveSizes` at the frame's eight words.

**No fact of the state uses where the library's code stands**: the facts of `mI` rest on `HostFacts` and `ThreadFacts`
(the image's labels, the GOT slots, the thread-locals) and on numbers, so the state's part carries over to the real
program with the library step (`spec_ofHost`, `Eventually.beside`, not on main). Only `MallocSpec` and `ReallocSpec` are
the library's. The host's `drain` is the model library's stand-in (`Place/Stand.lean`); C3.02's walk calls no `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.C302

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness XmssAsm.Witness
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.TwoState ProverAsm.Witness.EntryProve
open ProverAsm.Runtime.LibcWitness.Two (End tbE tb1 pE wE)
open ProverAsm.Witness.WarmProve (cellW scW ThreadFacts)
open ProverAsm.Witness.EntryLoaded (nat_add)
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Statement.Commit.X64 (frameAt frameWord PoolReady)
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript ProverAsm.Contract.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-! ## The state -/

/-- The IV's 32 bytes at `0x20003000`, the public input's 48 at `0x20004000`. -/
def esI (iv pi : Digest256) : List Ent :=
  [(0x20003000#64, 32, LeanVM.Protocol.KeccakHash.digestBytes iv), (0x20004000#64, 48, piBytes pi)]

section
variable [End] {G C : Label → Nat} {iv pi : Digest256}

/-- **The state at 2950.** -/
def mI (G C : Label → Nat) (iv pi : Digest256) : MachineData where
  regs := { rsp := 0x20100000, rbp := 0x20002F48, r9 := 0x20004000 }
  dmem := dT G C (esI iv pi)
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

omit [End] in
theorem dataI (iv pi : Digest256) : Data (esI iv pi) where
  len e he := by
    simp only [esI, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [LeanVM.Protocol.KeccakHash.digestBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    · simp [piBytes, piWords, wordBytes]
  lay := by simp only [esI, List.map_cons, List.map_nil]; decide
  area e he := by
    simp only [esI, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (dsimp only; decide)

theorem rspI : rspOf (mI G C iv pi) = 0x20100000#64 := rfl

theorem ivI : ivAddr (mI G C iv pi) = 0x20003000#64 := by
  show (0x20002F48 : UInt64).toBitVec + 184#64 = _
  decide

theorem r9I : reg (mI G C iv pi) .r9 = 0x20004000#64 := rfl

theorem stackI : rspOf (mI G C iv pi) - BitVec.ofNat 64 65536 = BitVec.ofNat 64 0x200F0000 := by rw [rspI]; decide

theorem scratchI {p : BitVec 64} (h : scratchRet (mI G C iv pi) 65536 p) : 0x200F0000 ≤ p.toNat ∧ p.toNat < 0x20100008 := by
  unfold scratchRet InRange at h
  rw [stackI] at h
  bv_omega

theorem frameI {i : Nat} (hi : i < 2888) : (frameAt (mI G C iv pi) i).toNat = 0x20100000 + i := by
  unfold frameAt ProverAsm.Statement.Commit.off
  rw [rspI]
  exact nat_add (by omega)

omit [End] in
theorem rcLen : ProverAsm.Statement.Keccak.rcBytes.length = rcSize := by decide +kernel

omit [End] in
/-- The round constants are below `0x5000000` or in the thread block. -/
theorem rcByte {q : BitVec 64} (h : InRange ProverAsm.Statement.TranscriptTier.rcAddr rcSize q) :
    q.toNat < 0x5000000 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) :=
  tableByte rc_mem (by rw [rcLen]; exact h)

omit [End] in
theorem rcApartI : Apart ProverAsm.Statement.TranscriptTier.rcAddr rcSize (BitVec.ofNat 64 0x200F0000) (65536 + 2888) := by
  have := apart_comm (apartTable (A := 0x200F0000) (n := 65536 + 2888) (by omega) (by omega) (by omega) rc_mem
    (by rw [rcLen]; decide))
  rwa [rcLen] at this

/-- `InitPre` at the IV `iv` and the public input `pi`. -/
theorem initI (hF : HostFacts G C) : InitPre 65536 iv pi (mI G C iv pi) where
  df := rfl
  align := by rw [rspI]; decide
  stack := ⟨by rw [rspI]; decide, by rw [rspI]; decide, by rw [stackI]; exact dT_mapped (dataI iv pi) (by omega)⟩
  noWrap := by unfold NoWrap; rw [rspI]; decide
  frame := by rw [rspI]; exact dT_mapped (dataI iv pi) (by omega)
  rc := ((file_at hF (dataI iv pi)).table _ rc_mem).1
  iv := by rw [ivI]; exact dT_holds (dataI iv pi) _ List.mem_cons_self
  pi := by rw [r9I]; exact dT_holds (dataI iv pi) _ (List.mem_cons_of_mem _ List.mem_cons_self)
  readsNoWrap r hr := by
    simp only [initReads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have := tableNoWrap rc_mem
      rwa [rcLen] at this
    · show NoWrap (ivAddr (mI G C iv pi)) digestSize
      rw [ivI]; unfold NoWrap; decide
    · show NoWrap (reg (mI G C iv pi) .r9) 48
      rw [r9I]; unfold NoWrap; decide
  readsApart r hr := by
    simp only [initReads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [stackI]
    rcases hr with rfl | rfl | rfl
    · exact rcApartI
    · show Apart (ivAddr (mI G C iv pi)) digestSize _ _
      rw [ivI]; unfold Apart; decide
    · show Apart (reg (mI G C iv pi) .r9) 48 _ _
      rw [r9I]; unfold Apart; decide

omit [End] in
/-- The runtime owns nothing from `0x20000000` on, and nothing below `0x10000000`. -/
theorem not_ownT {q : BitVec 64} (h : 0x20000000 ≤ q.toNat ∨ q.toNat < 0x10000000) : ¬ sT.own q := fun ho => by
  have := (own_at ho).1
  omega

/-- `ProveFrame` at `sT`. -/
theorem frameI' (hF : HostFacts G C) : ProveFrame (wrt 64) 65536 sT (mI G C iv pi) where
  align := (initI hF).align
  rtPre := by
    obtain ⟨hi, hla, hg⟩ := rtAt hF (dataI iv pi)
    refine ⟨(initI hF).stack, hi, hla, fun p hp => not_ownT (.inl (by have := scratchI hp; omega)), hg,
      fun l hl i hi' hs => ?_⟩
    obtain ⟨e, -, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    have h3 := scratchI hs
    rw [e, nat_add (by omega)] at h3
    omega
  noWrap := (initI hF).noWrap
  frame := (initI hF).frame
  own i hi := not_ownT (.inl (by rw [frameI hi]; omega))
  got := got_free hF fun q hq => by
    rw [rspI] at hq
    unfold InRange at hq
    bv_omega
  rc := (initI hF).rc
  rcNoWrap := by
    have := tableNoWrap rc_mem
    rwa [rcLen] at this
  rcOwn i hi := fun ho => by
    have h1 := rcByte (q := ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) (by
      unfold InRange
      bv_omega)
    have := (own_at ho).1
    omega
  rcApart := by rw [stackI]; exact rcApartI

/-- `ProveSizes` at the frame's words. -/
theorem sizesI : ProveSizes (frameWord (mI G C iv pi) 2104) (Vector.ofFn fun i : Fin 6 => frameWord (mI G C iv pi) (2056 + 8 * i))
    (frameWord (mI G C iv pi) 136) (mI G C iv pi) :=
  ⟨rfl, fun i h => by simp, rfl⟩

end

/-! ## On the joint host -/

/-- **The premises of C3.02 hold together with two threads**, for every program and public input: the placements, the
allocator's contracts, the stacks, `StartPre` at the program's IV and the public input's digest, and `ProveSizes`, at one
state on `hostS` whose runtime names worker `1` and has the pool of `T = 2` ready. On a host whose library is code;
beside the real program: with the library step. -/
theorem c302_two (program : LeanIsaProgram) (pi : PublicInput) :
    ∃ (k kd kr kf : Nat) (rt : Runtime) (S Sr : Nat) (σ : RtState) (logMem : Nat) (rows : Vector Nat 6) (ρ : Nat)
      (m : MachineData),
      Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
      Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd ∧
      Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr ∧
      Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf ∧
      MallocSpec rt Sr ∧ ReallocSpec rt Sr ∧ duplexStack + 16 ≤ S ∧ Sr + 96 ≤ S ∧
      StartPre rt S σ (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords program)) (LeanVM.publicInputDigest pi) m ∧
      ProveSizes logMem rows ρ m ∧
      σ.tls 1 ≠ 0 ∧ PoolReady σ 2 pE wE cellW (scW (startOf cellsAt)) m.dmem := by
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨kd, hd⟩ := placedS_Transcript_FiatShamirStateDuplex
  obtain ⟨kr, hr⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨kf, hf⟩ := placedS_Runtime_FinishGrowFiatShamir
  obtain ⟨⟨_, _, _, _, _, _, hmal, _, hre, _⟩, _⟩ := contracts_joint 64
  obtain ⟨_⟩ := WarmProve.end_exists
  let iv := LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords program)
  let dg := LeanVM.publicInputDigest pi
  exact ⟨k, kd, kr, kf, wrt 64, 65536, 64, sT, _, _, _, mI slotOf (startOf cellsAt) iv dg, hk, hd, hr, hf, hmal, hre,
    by decide, by decide, ⟨initI factsS, frameI' factsS⟩, sizesI,
    by rw [show sT.tls 1 = tbE 1 from rfl, tb1]; decide, pool_readyT factsS threadsS (dataI iv dg)⟩

#guard_axioms c302_two

end ProverX64V3Clmul.Runtime.Witness.Joint.C302
