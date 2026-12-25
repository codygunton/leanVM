module

public import Elf.X64.Sym.Cfg.AccRo
public import Elf.X64.Sym.WalkIn
public import Bridge.ProverAsm.Statement.Commit.X64
public import NativeProver.Transcript.Bytes

/-!
# The NTT's callees under any step relation, their accesses within given bytes

`run_layers`, its closures and `twiddle` are proved under any step relation `tr` that takes every step within
`Rd` and `Wr` (`step1Acc`), so that one proof gives the contract (`tr` the machine's step) and the confined one
(`step0In`). Here is what those proofs share:

- `EnvIn`, `exec_atR`, `exec_atRo`: a block of code from an environment whose regions are within `Rd` and `Wr`;
- `At2.callSR`: `At2.callS`, a call whose run may stop, under `tr`;
- `MemcpyIn`, `TwiddleIn`: `memcpy`'s and `twiddle`'s contracts as calls of a run under `tr`, called where what
  they access is within `Rd` and `Wr` (`TwiddleRd`: what `twiddle` reads); from the contracts themselves with
  `tr` the machine's step (`MemcpyIn.of`, `TwiddleIn.of`), and `memcpy` as one step of `step0In`
  (`MemcpyIn.leaf`);
- `TwiddleRun`: a step relation `twiddle`'s run goes under;
- `nttAt_unique`: the table of `standard(dim)` at an address has its two buffers in one place.
-/

namespace NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat}

/-- **`At2.callS` under any step relation `tr`**: a call leaf, the callee's run under `tr` returning or stopping. -/
theorem At2.callSR {tr : MachineState → (MachineState → Prop) → Prop} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {S : SState} {Stp : MachineState → Prop} (hA : At2 k m0 fsz Out H A P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually tr (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨
      Stp st2) st1 :=
  call_leafSR hpc hspec hPc (fun _ hpc2 hsp2 hq =>
    .done _ (.inl (At2.call_result hA hm hi hok hpc2 hsp2 hq hB))) fun _ h => .done _ (.inr h)

end

end

end NativeRustcX64.Sym.Cfg

namespace ProverAsm.Commit.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- A step relation of machine states. -/
abbrev StepRel : Type := MachineState → (MachineState → Prop) → Prop

/-! ## A block of code -/

/-- `env`'s regions are within `Rd`, its writable ones within `Wr`. -/
def EnvIn (env : Env) (Rd Wr : BitVec 64 → Prop) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
    Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → Wr (b + BitVec.ofNat 64 i))

section
variable [Host] {tr : StepRel} {Rd Wr : BitVec 64 → Prop}

/-- **A block of code under any step relation `tr`** that takes every step within `Rd` and `Wr` (`hlift`), from an
environment within them: `exec_atAcc`, then `cont`. -/
theorem exec_atR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {env : Env} (hin : EnvIn env Rd Wr)
    {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact Eventually.thenR hlift (exec_soundAcc hk hx hwf hret hm (fun r b n hb i hi => (hin r b n hb i hi).1)
    fun r b n hb hr i hi => (hin r b n hb i hi).2 hr) fun st h => cont st h.1 h.2

/-- **`exec_atR` for a block that writes no region of `ro`**: it runs too with the regions `ro` read-only (`hx`), so
the environment needs to be within `Rd` and `Wr` only so. -/
theorem exec_atRo (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {env : Env} {ro : List Nat}
    (hin : EnvIn { env with roRegions := ro } Rd Wr)
    {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog k)
    (hx : exec ds { S with roRegions := ro } = some ({ S' with roRegions := ro }, x))
    (hS' : S'.roRegions = env.roRegions) (hwf : env.WFRo) (hsub : ∀ r ∈ env.roRegions, r ∈ ro)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually tr R st') :
    Eventually tr R st :=
  exec_atR hlift hin hk hx (hwf.withRo hsub) hret hpc hm.withRo fun st' hm' hpc' => cont st'
    (by
      have h : Match env { S' with roRegions := env.roRegions } st'.data := hm'.withRo (ro := env.roRegions)
      rw [← hS'] at h
      exact h)
    (by cases x <;> simpa only [PcOk, eval_withRo, evalB_withRo] using hpc')

omit [Host] in
/-- An environment with no region is within any `Rd` and `Wr`. -/
theorem envIn_nil (m : MachineData) : EnvIn (Env.ofMachine m []) Rd Wr := fun _ _ _ h => nomatch h

/-! ## `memcpy` -/

/-- **`memcpy`'s contract as a call of a run under `tr`**, with `Sm` bytes of stack, where `Rd` and `Wr` hold what it
accesses: its source, its destination, its stack and return address. -/
def MemcpyIn (tr : StepRel) (Rd Wr : BitVec 64 → Prop) (Sm : Nat) : Prop :=
  SpecR tr (Kraken.label! "memcpy")
    (fun m ↦ (MemcpyPre m ∧ StackOk m Sm ∧ m.df = false) ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m Sm q → Rd q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m Sm q → Wr q)
    (fun m m' ↦ UpToScratch Sm MemcpyPost m m' ∧ m'.df = false)

/-- `memcpy`'s contract, for the machine's step. -/
theorem MemcpyIn.of {Sm : Nat} (h : MemcpySpec Sm) : MemcpyIn (step1 Host.exe) Rd Wr Sm := fun m hm => h m hm.1

/-- `memcpy`'s call as one step of `step0In`. -/
theorem MemcpyIn.leaf {rt : Runtime} {Sm : Nat} (hb : rt.budget ≤ Sm) : MemcpyIn (step0In Host.exe rt Rd Wr) Rd Wr Sm :=
  fun _ ⟨⟨h1, h2, h3⟩, h4, h5⟩ ↦ .step _ _ (.inr (.inl (.inl ⟨Sm, hb, rfl, h1, h2, h3, h4, h5, fun _ h ↦ h⟩))) fun _ h ↦ .done _ h

/-! ## `twiddle` -/

/-- **What `twiddle` reads**, entered at `m`: its stack and return address, its tables, and the table of
`standard(dim)` at RDI (`NttAt`). -/
def TwiddleRd (dim : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m twiddleStack q ∨ (∃ t ∈ tableRegions twiddleTables, InRange t.1 t.2 q) ∨
    ∃ ev tb, NttAt m.dmem (reg m .rdi) ev tb dim ∧ ∃ r ∈ nttRegions (reg m .rdi) ev tb dim, InRange r.1 r.2 q

/-- **`twiddle`'s contract as a call of a run under `tr`**, where `Rd` holds what it reads and `Wr` its stack and
return address. -/
def TwiddleIn (tr : StepRel) (Rd Wr : BitVec 64 → Prop) : Prop :=
  ∀ dim layer block, SpecR tr (Kraken.label! twiddleLabel)
    (fun m ↦ TwiddlePre dim layer block m ∧ (∀ q, TwiddleRd dim m q → Rd q) ∧
      ∀ q, scratchRet m twiddleStack q → Wr q) (TwiddlePost dim layer block)

/-- **A step relation `twiddle`'s run goes under**: `tr` takes every step within `Rd` and `Wr`, which hold what
`twiddle`, entered at `m0`, accesses. -/
class TwiddleRun (tr : StepRel) (dim : Nat) (m0 : MachineData) where
  Rd : BitVec 64 → Prop
  Wr : BitVec 64 → Prop
  lift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P
  rd : ∀ q, TwiddleRd dim m0 q → Rd q
  wr : ∀ q, scratchRet m0 twiddleStack q → Wr q

/-- The machine's step takes every step. -/
@[reducible] def TwiddleRun.step1 {dim : Nat} {m0 : MachineData} : TwiddleRun (step1 Host.exe) dim m0 :=
  ⟨fun _ => True, fun _ => True, fun _ _ h => Kraken.Effects.AllAcc.all h, fun _ _ => trivial, fun _ _ => trivial⟩

/-- `twiddle`'s contract, for the machine's step. -/
theorem TwiddleIn.of (h : TwiddleSpec) : TwiddleIn (step1 Host.exe) Rd Wr :=
  fun dim layer block m hm => h dim layer block m hm.1

end

/-! ## The table's buffers -/

/-- The value of a `usize` in memory. -/
private theorem usize_unique {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : UsizeAt d a n) (h' : UsizeAt d a n') :
    n = n' := by
  have hl : ∀ w : UInt64, (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := fun w => by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  have hw := NativeProver.Transcript.wordBytes_injective (List.ext_getElem
    (by rw [hl, hl] : (LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64).length =
      (LeanVM.Protocol.KeccakHash.wordBytes n'.toUInt64).length)
    fun i h1 h2 => Option.some.inj ((h.2 i h1).symm.trans (h'.2 i h2)))
  have := congrArg UInt64.toNat hw
  simpa [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] using this

/-- **The table of `standard(dim)` at an address has its two buffers in one place.** -/
theorem nttAt_unique {d : DataMem} {p ev tb ev' tb' : BitVec 64} {dim dim' : Nat} (h : NttAt d p ev tb dim)
    (h' : NttAt d p ev' tb' dim') : ev = ev' ∧ tb = tb' := by
  obtain ⟨⟨⟨_, -, h1, -⟩, -⟩, ⟨_, -, h2, -⟩, -⟩ := h
  obtain ⟨⟨⟨_, -, h1', -⟩, -⟩, ⟨_, -, h2', -⟩, -⟩ := h'
  exact ⟨BitVec.eq_of_toNat_eq (usize_unique h1 h1'), BitVec.eq_of_toNat_eq (usize_unique h2 h2')⟩

end

end ProverAsm.Commit.X64
