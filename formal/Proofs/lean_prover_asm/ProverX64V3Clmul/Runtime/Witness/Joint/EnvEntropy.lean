
import ProverX64V3Clmul.Runtime.Witness.Joint.RandomState
import ProverX64V3Clmul.Shim.C12.DbgProfLookupTarget
import ProverX64V3Clmul.Shim.C12.EntropyTarget
import ProverAsm.Runtime.LibcWitness.Pinned.Getenv
import ProverAsm.Witness.ColdLib
import ProverAsm.Heavy

/-!
# C12.16 and C12.17 (entropy) on the joint host

The premises of the texts hold together on `Place.Stand.hostS` (`Joint/Host.lean`), and the texts give their conclusions:

- **C12.16** (`Deployment.C12.Target.dbgProfLookup`): `std::env::var::inner` and `getenv`'s wrapper are placed; the witness's
  `getenv`, which returns null for each name, meets the external premise `dbgProfAbsentGetenv rt S0` at each stack
  (`dbgProfAbsentGetenv_of`, on each host that places it); `memcpy` meets its contract. So `EnvVarDbgProfSpec rt S` holds for each
  runtime and each `S ≥ S0 + 512`.
- **C12.17 (entropy)** (`Deployment.C12.Target.entropyReturnFrame`): `hashmap_random_keys` and its five callees are placed
  (`randomPlacedS`), and the witness's C library meets `HrkCallsOn` in each execution (from `hrkLibc_of`, `RandomState.lean`), for the runtime `wrt B`.
  So each execution that enters the function has one of the named ends, for each `S ≥ 832 + B`.

**What it shows.** The premises do not contradict each other or the placed code. The witness's `getenv` and C library are
stand-ins: that the process's environment has no `DBG_PROF`, and the real C library's contracts, stay assumptions.

**Not built: a starting state.** Both conclusions are for each state of a precondition; no state is built here
that meets one: for C12.16 a state with `EnvVarPre rt S σ` (the key `DBG_PROF` at RSI, `ENV_LOCK` free, the GOT slots), for
C12.17 one with `LeafPre` and `PathMaskAt` (the 16-byte output, `OS_FUNCTIONS`' state, the runtime, the path's constant).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.LibcWitness
open ProverAsm.Witness ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.LibHost


/-- **The witness's `getenv` meets C12.16's external premise** on each host that places it and keeps the direction flag: it
returns null and changes no byte. -/
theorem dbgProfAbsentGetenv_of [Host] {k : Nat} (hp : NativeRustcX64.Placed getenvCode k) (hdf : DfKept) (rt : Runtime) (S0 : Nat) :
    Deployment.C12.Target.dbgProfAbsentGetenv rt S0 := by
  refine ProverX64V3Clmul.Execute.ExecOnce.getenvDbgProfSpec_iff.mp (ProverX64V3Clmul.Execute.ExecOnce.getenvDbgProfSpec_of_absent fun m hm ↦ ?_)
  refine (spec_df' hdf (P := fun m ↦ StackOk m S0 ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
      BytesAt m.dmem (reg m .rdi) ("DBG_PROF".toUTF8.toList ++ [0]))
    (Q := fun m m' ↦ reg m' .rax = 0#64 ∧ NoEffectPost S0 m m') (fun _ h ↦ h.2.2.1) (fun m hm ↦ ?_) m hm).mono
    fun _ ⟨h1, h2, ⟨h3, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩
  have b0 : gv0.IsInfixAt Host.prog k :=
    (List.isInfixAt_flatten (ls := getenvBlocks) (i := 0) rfl).trans hp.1 (by simp [gv0])
  have b1 : gv1.IsInfixAt Host.prog (k + gv0.length) :=
    (List.isInfixAt_flatten (ls := getenvBlocks) (i := 1) rfl).trans hp.1 (by simp [gv1])
  rw [show Kraken.label! "getenv" = Host.addrOf k from hp.label (j := 0) rfl]
  refine exec_at (st := ⟨m, Host.addrOf k⟩) b0 e_gv0 (Env.wf_nil _) (fun _ h ↦ nomatch h) rfl (match_nil _)
    fun st1 hm1 hpc1 ↦ ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  have hr1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl rfl
  have ha1 : reg st1.data .rax = 0#64 := hm1.regs .rax _ rfl
  refine (ret_then b1 e_gv1 rfl rfl rfl (by decide) hpc1 (stackOk_zero hm.1) hr1 fun _ _ ↦ by rw [hd1]).mono
    fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h4.trans ha1, fun p _ ↦ by rw [h3.trans hd1], hs1.trans h5⟩

section

attribute [local instance high] hostS
attribute [local instance high] instLabelsOfHost

/-- The witness's `getenv` is placed on the host. -/
theorem getenvS : ∃ k, NativeRustcX64.Placed getenvCode k :=
  ⟨_, lib_part _ _ _ labelsS (infix_right (infix_right (infix_right (infix_left (infix_left (self_infix _))))))⟩

/-- **C12.16 on the joint host**: the premises of the text hold together, for each runtime and each stack
`S0 + 512 ≤ S`, and the lookup of `DBG_PROF` meets `EnvVarDbgProfSpec`. -/
example (rt : Runtime) (S0 S : Nat) (hS : S0 + 512 ≤ S) : ∃ k k',
    NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k ∧
    NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k' ∧
    Deployment.C12.Target.dbgProfAbsentGetenv rt S0 ∧ MemcpySpec rt S0 ∧ EnvVarDbgProfSpec rt S := by
  obtain ⟨k, hk⟩ := placedS (f := Place.Runtime1.fEnvVarInner)
    (ColdLib.in_Runtime1 (List.mem_of_getElem? (show Place.Runtime1.fns[13]? = some Place.Runtime1.fEnvVarInner from rfl))) (by decide +kernel)
  obtain ⟨k', hk'⟩ := placedS (f := Place.Runtime1.fGetenv0) (ColdLib.in_Runtime1 (by simp [Place.Runtime1.fns])) (by decide +kernel)
  obtain ⟨_, hg⟩ := getenvS
  have ha := dbgProfAbsentGetenv_of hg dfKeptS rt S0
  obtain ⟨-, ⟨_, hc⟩, -⟩ := stand_placed
  have hmc : MemcpySpec rt S0 := memcpy_contract dfKeptS (NativeRustcX64.Mem.Memcpy.memcpy_spec hc)
  exact ⟨k, k', hk, hk', ha, hmc, Deployment.C12.Target.dbgProfLookup_holds rt S0 S k k' hk hk' ha hmc hS⟩

/-- **C12.17 (entropy) on the joint host**: the six functions are placed and the witness's C library meets `HrkCallsOn` in each execution, for the
runtime `wrt B`. So for each stack `832 + B ≤ S` an execution that enters `hashmap_random_keys` has one of the named ends. -/
example (B S : Nat) (hS : 832 + B ≤ S) (r : Nat → MachineState) (p : Nat) (σ : RtState) (m : MachineData) (ht : ProverX64V3Clmul.DispKit.Trace r) (hb : (r 0).data.fsBase = Host.tp)
    (h0 : r p = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩) (hm : LeafPre (wrt B) S σ m) (hc : PathMaskAt m.dmem) :
    ∃ j, p ≤ j ∧ (ProverX64V3Clmul.DispKit.BackFrom m (r j) ∧ LeafPost (wrt B) S σ m (r j).data ∨
      ∃ i, p ≤ i ∧ (EntropyAt r i seenE bumpW m j ∨ EntropyEndless r i bumpW m ∨ EntropyBlocked r i m j)) := by
  obtain ⟨_, he⟩ := entropyS
  obtain ⟨_, hsy⟩ := syscallS
  have hL := hrkLibc_of dfKeptS he (ownsBump_wrt B) B (syscall_spec (rt := wrt B) dfKeptS hsy B bumpW)
  have P := randomPlacedS
  obtain ⟨_, h1⟩ := P.leaf
  obtain ⟨_, h2⟩ := P.error
  obtain ⟨_, h3⟩ := P.device
  obtain ⟨_, h4⟩ := P.openC
  obtain ⟨_, h5⟩ := P.interrupted
  obtain ⟨_, h6⟩ := P.once
  exact Deployment.C12.Target.entropyReturnFrame_holds _ S B bumpW seenE _ _ _ _ _ _ hS h1 h2 h3 h4 h5 h6 r p σ m ht hb (hL.calls.on ht hb) h0 hm hc

end

#guard_axioms dbgProfAbsentGetenv_of

end ProverX64V3Clmul.Runtime.Witness.Joint
