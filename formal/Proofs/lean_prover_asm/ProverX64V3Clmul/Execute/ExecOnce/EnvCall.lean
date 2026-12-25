module

public import ProverX64V3Clmul.Execute.ExecOnce.Glue1

/-!
# `execute_once` (x86-64): the lookup of `DBG_PROF` (1188 to 1212)

`execute_once` calls `std::env::var::inner(&res, "DBG_PROF", 8)` (1192: RDI `208(%rsp)`, RSI the key
`.Lanon.fa7bb112913a791c48da4d7d7df50f96.456`, RDX `8`), then tests the result: `je` at 1195 and at
1209 on its tag word (`0` is `Ok`, the profile), `jle` at 1212 on its second word (a `NotUnicode`
value's capacity, freed when positive). The runtime's `EnvVarDbgProfSpec` (`Statement/Runtime/Env.lean`)
gives `Err(VarError::NotPresent)`: the tag `1`, the second word `2 ^ 63`, whose sign bit is set. So
neither `je` is taken and the `jle` is: the profile stays off and nothing is freed.

- `Entry.key_of_statics`: the key's 8 bytes, an area of the entry, from `ExecOnceStatics`' own
  read-only data (`ExecOnceRo.key`), as `Entry.tmpl_of_statics` for the template.
- `envVarPre_of`: `EnvVarPre` at the call from the walk's facts there.
- `envVar_guards`: the result's words decide the three guards.

The call step from `c1153`'s leaf (`call_c1153_0`) to the cut after the call (`c1193`, the result's
words ghosts `171` and `172`, `drafts/proof-b/ExploreExecOnceEnv-append.lean`) takes `At2.call` with
`EnvVarDbgProfSpec`, `CallEff.of_rtpost_in` (the gift the result's 32 bytes, `NoGift`) and these
lemmas; it belongs with the P1 composition at `c1153` (owner: the ExecOnce P1 walk).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- `Entry`'s key: the key `DBG_PROF`'s 8 bytes, an area of the entry, from the statics' own
read-only data at the contract's stack. Producer of `ExecOnceRo.key`: the entry's statics, as for the
template. -/
theorem Entry.key_of_statics [Host] {c : Call} {objs : List Region}
    (h : ExecOnceStatics c.σ c.m0.dmem (stackRegion c.m0 (c.S + frameSize)) objs) :
    c.fr.Area (addrOf dbgProfKeyLabel) dbgProfKey.length ∧
      BytesAt c.m0.dmem (addrOf dbgProfKeyLabel) dbgProfKey := by
  have hr : (addrOf dbgProfKeyLabel, dbgProfKey.length) ∈ execOnceRoRegions :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hnw := h.ro.noWrap _ hr
  refine ⟨⟨fun i hi => ?_, hnw, Apart.symm' (h.ro.offStack _ hr),
    fun i hi => h.ro.notOwned _ ⟨_, hr, inRange_of_lt hnw hi⟩⟩, h.ro.key⟩
  rw [h.ro.key i hi]
  rfl

/-- **std's `ENV_LOCK` at `execute_once`'s entry**: free, its 12 bytes an area of the entry, apart from the
GOT slots and from the key's bytes. Open hypothesis; its producer is the entry image, by
`ProverAsm.Statement.X64.envLock_of_entry` and `statics_apart`, through the callers' frames. -/
structure EnvLock [Kraken.Labels] (c : Call) : Prop where
  word : WordAt c.m0.dmem (addrOf envLockLabel) 4 0
  area : c.fr.Area (addrOf envLockLabel) 12
  got : GotApart (addrOf envLockLabel) 12
  key : ∀ i < 12, ¬ InRange (addrOf dbgProfKeyLabel) 8 (addrOf envLockLabel + BitVec.ofNat 64 i)

/-- **`EnvVarPre` at the call** (1192): the runtime's precondition, RSP `8` modulo `16`, the
direction flag clear, RDX `8`, RSI the key, whose 8 bytes are there, not wrapping around and off the
call's stack, the result's 32 bytes at RDI, and std's `ENV_LOCK` free (`EnvLockAt`). -/
theorem envVarPre_of [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData}
    (hpre : RtPre rt S σ m) (hal : (rspOf m).toNat % 16 = 8) (hdf : m.df = false)
    (hdx : (reg m .rdx).toNat = 8) (hsi : reg m .rsi = addrOf dbgProfKeyLabel)
    (hkey : BytesAt m.dmem (addrOf dbgProfKeyLabel) dbgProfKey)
    (hknw : NoWrap (addrOf dbgProfKeyLabel) 8)
    (hks : ∀ i < 8, ¬ scratchRet m S (addrOf dbgProfKeyLabel + BitVec.ofNat 64 i))
    (hmap : Mapped m.dmem (reg m .rdi) 32) (hnw : NoWrap (reg m .rdi) 32)
    (hga : GotApart (reg m .rdi) 32)
    (hres : ∀ i < 32, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i))
    (hlock : EnvLockAt S σ (fun p ↦ InRange (reg m .rdi) 32 p ∨ InRange (addrOf dbgProfKeyLabel) 8 p) m) :
    EnvVarPre rt S σ m :=
  ⟨hpre, hal, hdf, hdx, hsi ▸ hkey, hsi ▸ hknw, hsi ▸ hks, hmap, hnw, hga, hres, hsi ▸ hlock⟩

/-- **The guards after the lookup**: the tag word is not `0` (`je` at 1195 and 1209 not taken: no
profile), the second word has its sign bit set (`test; jle` at 1212 taken: no `NotUnicode` value to
free). -/
theorem envVar_guards {d : DataMem} {res : BitVec 64} (h0 : WordAt d res 8 1)
    (h1 : WordAt d (res + 8#64) 8 (2 ^ 63)) :
    wordOf d res 8 ≠ 0 ∧ 2 ^ 63 ≤ wordOf d (res + 8#64) 8 :=
  ⟨by rw [h0.2]; decide, Nat.le_of_eq h1.2.symm⟩

/-- **The lookup's result, from the contract**: `EnvVarPost` gives the guards' words. -/
theorem envVar_post_guards [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState}
    {m m' : MachineData} (h : EnvVarPost rt S σ m m') :
    wordOf m'.dmem (reg m .rdi) 8 ≠ 0 ∧ 2 ^ 63 ≤ wordOf m'.dmem (reg m .rdi + 8#64) 8 :=
  let ⟨_, _, _, _, _, h0, h1⟩ := h
  envVar_guards h0 h1

end

end ProverX64V3Clmul.Execute.ExecOnce
