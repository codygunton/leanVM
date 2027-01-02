import ProverX64V3Clmul.Runtime.Witness.Joint.EnvEntropy
import ProverX64V3Clmul.Runtime.Witness.Joint.LibBase
import ProverAsm.Runtime.X64.EnvLookup.Env
import ProverAsm.Heavy

/-!
# C12.16 on the base state: the lookup of `DBG_PROF` at its entry

`dbgProfLookup_base` takes all premises of `Deployment.C12.Target.dbgProfLookup` at once on the base state (`LibBase`: a pool of two threads, a live block of 64 bytes, owned bytes), and the entry's
precondition of the lookup (`EnvVarPre`) at a state on it: the key `DBG_PROF` at `0x20002000`, the result's 32 bytes at `0x20003000`, RSP `0x20100008`, a stack of `576 = 64 + 512` bytes.
`ENV_LOCK` is free in the image (the first state of a process), and the GOT slots of `getenv` and `strlen` are the loader's. The row's theorem then gives the lookup's return, `Err(NotPresent)`.

**The stand-ins**: the `getenv` of the host is the witness library's, which returns null for each name (`dbgProfAbsentGetenv_of`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.C12

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.TwoState
open ProverX64V3Clmul.Runtime.Witness.Joint
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The call's data: the key, at `0x20002000`. -/
def esEnv : List ProverAsm.Witness.Commit.Ent := [(0x20002000#64, 8, dbgProfKey)]

theorem data_env : Data esEnv where
  len := by simp [esEnv, dbgProfKey]
  lay := by
    show ProverAsm.Witness.Commit.LayOk [(0x20002000#64, 8)]
    decide
  area := by
    simp only [esEnv, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    decide

/-- The state at the lookup's entry: the result at RDI, the key at RSI, its length `8` in RDX. -/
def mEnv [End] : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20003000, rsi := 0x20002000, rdx := 8 }
  dmem := dT slotOf (startOf cellsAt) esEnv
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

section
variable [End]

theorem mEnv_stack : StackAt mEnv 576 0x200F0008 0x20100008 := ⟨rfl, by decide, by decide, by decide⟩

private theorem env_reg : reg mEnv .rdi = 0x20003000#64 ∧ reg mEnv .rsi = 0x20002000#64 ∧ reg mEnv .rdx = 8#64 ∧ rspOf mEnv = 0x20100008#64 :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [End] in
private theorem env_lock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel

private theorem env_off {A n : Nat} (h1 : 0x20002000 ≤ A) (h2 : A + n ≤ 0x200F0008) {q : BitVec 64} (hq : InRange (BitVec.ofNat 64 A) n q) :
    ¬ scratchRet mEnv 576 q ∧ ¬ sT.own q ∧ 0x20000000 ≤ q.toNat ∧ q.toNat < 0x200F0008 := by
  have := rgN hq (by omega)
  refine ⟨fun h => ?_, fun h => ?_, by omega, by omega⟩
  · have := mEnv_stack.inside h
    omega
  · have := (own_at h).1
    omega

theorem mEnv_pre : EnvVarPre (wrt 64) 576 sT mEnv := by
  obtain ⟨ed, es, en, er⟩ := env_reg
  have hs := mEnv_stack
  have hw : WordAt mEnv.dmem (addrOf envLockLabel + BitVec.ofNat 64 0) 4 0 := by
    have h := EntryProve.zero_at factsS (l := envLockLabel) (o := 0) (n := 4) (by decide +kernel) (by decide)
    exact dT_static_word data_env env_lock (by decide +kernel) (by decide +kernel) (by decide) h
  rw [BitVec.add_zero] at hw
  have hlock : ∀ i < 12, ¬ scratchRet mEnv 576 (addrOf envLockLabel + BitVec.ofNat 64 i) ∧ ¬ sT.own (addrOf envLockLabel + BitVec.ofNat 64 i) ∧
      0x1000000 ≤ (addrOf envLockLabel + BitVec.ofNat 64 i).toNat ∧ (addrOf envLockLabel + BitVec.ofNat 64 i).toNat < 0x5000000 := fun i hi => by
    have hq : InRange (addrOf envLockLabel) 12 (addrOf envLockLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    have hl := win_low factsS (win_of0 factsS (ProverAsm.Witness.ImageWindows.static_labels env_lock) (by decide) hq)
    exact ⟨fun h => by have := hs.inside h; omega, dT_static_own env_lock hq, hl.1, hl.2⟩
  have slots : ∀ l ∈ (["getenv", "strlen"] : List Label), SlotBound mEnv l ∧ NoWrap (gotAddr l) 8 ∧ Apart (reg mEnv .rdi) 32 (gotAddr l) 8 ∧
      Apart (addrOf envLockLabel) 12 (gotAddr l) 8 ∧ ∀ i < 8, ¬ sT.own (gotAddr l + BitVec.ofNat 64 i) ∧ ¬ scratchRet mEnv 576 (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl
    have hg : l ∈ proveImageAll.got := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> decide +kernel
    obtain ⟨e, h1, h2⟩ := factsS.slot l (List.mem_append_left _ (List.mem_append_left _ hg))
    have hb : ∀ i < 8, (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := fun i hi => by
      rw [e, nat_add (by omega)]
      omega
    refine ⟨(loader_at factsS data_env (m := mEnv) rfl).got l hg, ?_, ?_, ?_, fun i hi => ⟨fun ho => ?_, fun h => ?_⟩⟩
    · unfold NoWrap
      rw [e, nat_ofNat (by omega)]
      omega
    · unfold Apart
      have hr : (0x20003000#64).toNat = 0x20003000 := by decide
      rw [ed, e, hr, nat_ofNat (A := slotOf l) (by omega)]
      omega
    · unfold Apart
      have := static_addr env_lock
      rw [e, nat_ofNat (A := slotOf l) (by omega)]
      omega
    · have := (own_at ho).1
      have := hb i hi
      omega
    · have := hs.inside h
      have := hb i hi
      omega
  refine ⟨hs.rtPre factsS data_env rfl, by rw [er]; decide, rfl, by rw [en]; decide, dT_holds data_env _ List.mem_cons_self, by unfold NoWrap; rw [es]; decide,
    fun i hi => ?_, by rw [ed]; exact dT_mapped data_env (A := 0x20003000) (n := 32) (by decide), by unfold NoWrap; rw [ed]; decide,
    by rw [ed]; exact got_free factsS fun q hq => by have := rgN (A := 0x20003000) (n := 32) hq (by decide); omega, fun i hi => ?_,
    ⟨hw, dT_static_mapped data_env env_lock, ?_, ?_, fun i hi => ?_⟩, slots⟩
  · have h := (env_off (A := 0x20002000) (n := 8) (by decide) (by decide) (ProverAsm.Runtime.inRange_add hi)).1
    rw [es]
    exact h
  · have h := env_off (A := 0x20003000) (n := 32) (by decide) (by decide) (ProverAsm.Runtime.inRange_add hi)
    rw [ed]
    exact ⟨h.2.1, h.1⟩
  · unfold NoWrap
    have := static_addr env_lock
    omega
  · exact got_free factsS fun q hq => (win_low factsS (win_of0 factsS (ProverAsm.Witness.ImageWindows.static_labels env_lock) (by decide) hq)).1 |> fun h => by
      have := static_addr env_lock
      omega
  · have h := hlock i hi
    refine ⟨h.1, h.2.1, fun hq => ?_⟩
    rw [ed, es] at hq
    rcases hq with hq | hq
    · have := rgN (A := 0x20003000) (n := 32) hq (by decide)
      omega
    · have := rgN (A := 0x20002000) (n := 8) hq (by decide)
      omega

/-- **C12.16: all premises of `dbgProfLookup` hold together on the base state, and the lookup returns `Err(NotPresent)` from the entry `mEnv`.** The stack `S0 = 64` of the C library's calls,
and `576 = 64 + 512` for the lookup. -/
theorem dbgProfLookup_base : ∃ k k', NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k ∧
    NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k' ∧
    Deployment.C12.Target.dbgProfAbsentGetenv (wrt 64) 64 ∧ MemcpySpec (wrt 64) 64 ∧ 64 + 512 ≤ 576 ∧ LibBase mEnv ∧
    EnvVarPre (wrt 64) 576 sT mEnv ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf mEnv ∧ rspOf st.data = rspOf mEnv + 8#64 ∧ EnvVarPost (wrt 64) 576 sT mEnv st.data ∧
      st.data.df = false) ⟨mEnv, Kraken.label! envVarLabel⟩ := by
  obtain ⟨k, hk⟩ := placedS (f := Place.Runtime1.fEnvVarInner)
    (ColdLib.in_Runtime1 (List.mem_of_getElem? (show Place.Runtime1.fns[13]? = some Place.Runtime1.fEnvVarInner from rfl))) (by decide +kernel)
  obtain ⟨k', hk'⟩ := placedS (f := Place.Runtime1.fGetenv0) (ColdLib.in_Runtime1 (by simp [Place.Runtime1.fns])) (by decide +kernel)
  obtain ⟨_, hg⟩ := getenvS
  have ha := dbgProfAbsentGetenv_of hg dfKeptS (wrt 64) 64
  obtain ⟨-, ⟨_, hc⟩, -⟩ := stand_placed
  have hmc : MemcpySpec (wrt 64) 64 := memcpy_contract dfKeptS (NativeRustcX64.Mem.Memcpy.memcpy_spec hc)
  have hspec := Deployment.C12.Target.dbgProfLookup_holds (wrt 64) 64 576 k k' hk hk' ha hmc (by decide)
  exact ⟨k, k', hk, hk', ha, hmc, by decide, libBase_of data_env rfl, mEnv_pre, hspec sT mEnv mEnv_pre⟩

end

#guard_axioms mEnv_pre
#guard_axioms dbgProfLookup_base

end ProverX64V3Clmul.Runtime.Witness.C12
