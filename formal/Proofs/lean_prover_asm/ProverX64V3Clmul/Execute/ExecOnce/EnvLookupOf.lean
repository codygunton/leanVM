module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
public import ProverAsm.Runtime.X64.EnvLookup.Inner
import ProverAsm.Model.Shim.Basic
import ProverAsm.Runtime.BarFix
import ProverAsm.Runtime.LibcWitness.Common
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the lookup of `DBG_PROF` from `getenv`'s contract

- `EnvLookupSite.of_getenv`: the lookup's contract at its site, from the placed code of `std::env::var::inner` and of `getenv`'s closure, `memcpy` and `getenv`;
- **`envLookup_once`**: the same as `once_closed_in` takes it, where its other premises give `memcpy`, the stack and the place of `ENV_LOCK`;
- `getenvDbgProfSpec_of_absent`: `getenv`'s contract as the lookup takes it, from the one that says only that the call has no effect and returns `0`.

**Premises that stay**: `GetenvDbgProfSpec`, that the C library's `getenv` returns `0` at the key `DBG_PROF`: the variable is not set. It is a statement about the process,
it is no part of `RuntimeContracts`, and nothing here proves it. And the two bodies' places in the program: `Getenv0` is in the list `proverFunctions`, `EnvVarInner` in
`proverFunctionsMore`.

`GetenvDbgProfSpec` lets `getenv` change the runtime's own memory, with the live blocks and the hole kept. The premise of `getenvDbgProfSpec_of_absent` does not, so it is
the stronger assumption, and the converse does not follow.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)

public section

private theorem key_bytes : "DBG_PROF".toUTF8.toList = dbgProfKey := by
  rw [ProverAsm.Model.Shim.ByteArray.toList_eq]
  decide +kernel

private theorem lock_static : (envLockLabel, 12) ∈ proveImage.statics := by decide +kernel

/-- **`getenv`'s contract at `DBG_PROF`**, from a call that returns `0`, writes only its scratch stack and keeps the saved registers. It takes less of the state than
`GetenvDbgProfSpec` does. This is a supplier only, for a model of the library: the real `getenv` reads the environment, so `h` is not true of it. -/
theorem getenvDbgProfSpec_of_absent [Host] {rt : Runtime} {S : Nat}
    (h : Spec (Kraken.label! "getenv")
      (fun m ↦ StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ BytesAt m.dmem (reg m .rdi) ("DBG_PROF".toUTF8.toList ++ [0]))
      (fun m m' ↦ reg m' .rax = 0#64 ∧ NoEffectPost S m m' ∧ m'.df = false)) : GetenvDbgProfSpec rt S := by
  intro σ m hm
  obtain ⟨hrt, hdf, hal, hb, -, -⟩ := hm
  have hb' : BytesAt m.dmem (reg m .rdi) ("DBG_PROF".toUTF8.toList ++ [0]) := by
    rw [key_bytes]
    exact hb
  refine (h m ⟨hrt.1, hal, hdf, hb'⟩).mono fun st ⟨a, b, hax, ⟨hso, hsv⟩, hdf'⟩ ↦ ?_
  have hinv : rt.Inv σ st.data.dmem := rt.inv_frame σ _ _ hrt.2.1 fun p hp ↦ hso p fun hs ↦ hrt.2.2.2.1 p (LibcWitness.scratch_scratchRet hs) hp
  have hpost : RtPost rt S σ σ (fun _ ↦ False) m st.data :=
    LibcWitness.rtPost_frame hrt hsv hsv.2 hinv (fun p hp ↦ hso p fun hs ↦ hp (.inr (.inl hs))) fun _ _ _ _ h ↦ h
  have hhole : HoleKept m st.data := fun p _ hn ↦ by
    -- the scratch stack is data memory
    have hs : ¬ scratch m S p := fun hs ↦ by
      have hx := BarFix.mapped hrt.1.2.2 (LibcWitness.scratch_scratchRet hs)
      rw [Option.isNone_iff_eq_none.mp hn] at hx
      cases hx
    rw [hso p hs]
    exact hn
  exact ⟨a, b, ⟨σ, hpost, rfl, hhole⟩, hdf', hax⟩

/-- `GetenvDbgProfSpec`, written out, with the key as a string: the external premise of the frozen target (`dbgProfAbsentGetenv`). -/
theorem getenvDbgProfSpec_iff [Host] {rt : Runtime} {S : Nat} : GetenvDbgProfSpec rt S ↔ ∀ σ, Spec (Kraken.label! "getenv")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      BytesAt m.dmem (reg m .rdi) ("DBG_PROF".toUTF8.toList ++ [0]) ∧ NoWrap (reg m .rdi) 9 ∧
      ∀ i < 9, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i))
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
      m'.df = false ∧ reg m' .rax = 0#64) := by
  rw [key_bytes]
  exact Iff.rfl

/-- **The lookup's contract at its site in `execute_once`**, from the placed code and the two calls. `hge`: `DBG_PROF` is not set. -/
theorem EnvLookupSite.of_getenv [Host] {rt : Runtime} {k k' S0 S off : Nat} (hp : Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k)
    (hp' : Placed ProverX64V3Clmul.Runtime.Getenv0.code k') (hge : GetenvDbgProfSpec rt S0) (hmc : MemcpySpec rt S0) (hS : S0 + 512 ≤ S)
    (hnw : NoWrap (addrOf envLockLabel) 12) : EnvLookupSite rt S off :=
  .of_spec (ProverAsm.Runtime.X64.EnvLookup.Inner.envVar_dbg hp hp' hge hmc hS) hnw

/-- **The lookup's contract as `once_closed_in` takes it**: `hs`, `hRC`, `h1` and `h3` are premises of that theorem. `hvar`, `hget`: the placed code; `hge`: `DBG_PROF` is
not set. -/
theorem envLookup_once [CallShape] [Host] {rt : Runtime} {tb : BitVec 64} {off S0 Sl Sw Sc S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData}
    (hvar : ∃ k, Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k) (hget : ∃ k, Placed ProverX64V3Clmul.Runtime.Getenv0.code k)
    (hge : GetenvDbgProfSpec (rt.withBudget Sl) Sl) (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (h1 : Sl + 6128 ≤ Sc)
    (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off := by
  obtain ⟨_, hk⟩ := hvar
  obtain ⟨_, hk'⟩ := hget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have hnw : NoWrap (addrOf envLockLabel) 12 := hs.image.link.link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, lock_static, rfl⟩))
  exact .of_getenv hk hk' hge hRC.1.2.2.1 (by omega) hnw

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.getenvDbgProfSpec_of_absent
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.EnvLookupSite.of_getenv
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.envLookup_once
