module

public import ProverX64V3Clmul.KeccakGkr.Prove.SwCall
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Assemble
public import ProverX64V3Clmul.KeccakGkr.Prove.MidRun
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Spec
public import ProverAsm.Heavy

/-!
# `Witness::prove` meets its contract (x86-64)

`prove_spec`: `ProveSpec` from the function's segments, each a theorem of its own module, under the
callees' contracts `ProveH`:

| from | to | theorem |
| --- | --- | --- |
| the entry | `c64`, the segment sampled | `to_seg` |
| `c64` | `c104`, the point | `c64_step`, `c94_step` |
| `c104` | `c144`, the copies | `to_144` |
| `c144` | `c207`, the claim's clone and its `mu` table | `to_207` |
| `c207` | `c267`, `slot_weights` | `c207_to_267` (`sw_spec`) |
| `c267` | `c1658`, the sums | `mid_267_1658_of` |
| `c1658` | the return, the layers and `open` | `mid_to_return` |
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillDbl (FillDblPre FillDblPost)
open ProverX64V3Clmul.Mle.FillTab (Disp)

@[expose] public section

/-- **The callees' contracts `Witness::prove` takes**, for the runtime `rt`, `S` bytes of stack for
its callees, `Sc` for the dispatch's, the dispatch `X` and the layer prover `pl`. The sums'
contracts (`MidH`) hold of every call of `rt`, `S` and `X` whose `WORKER_ID` `tls_index` is in
place (`ProvePre.wtls`): only `ValueDispH` reads the call's memory, and only there. -/
structure ProveH [Host] (rt : Runtime) (S Sc : Nat) (X : Disp)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim) : Prop where
  dfKept : DfKept
  sampleVec : SampleVecSpec rt S
  malloc : MallocSpec rt S
  memcpy : MemcpySpec S
  free : FreeSpec rt S
  rustAlloc : RustAllocSpec rt S
  rustAllocZeroed : RustAllocZeroedSpec rt S
  fillDbl : ∀ r, Spec (Kraken.label! fillDblSym) (FillDblPre r) (FillDblPost r)
  eqTable : Mle.EqTab.EqTableSpec rt Sc X
  /-- `slot_weights`' code placed, and `malloc`'s contract on the stack below its frame. -/
  swPlaced : ∃ k, Placed OpenSlotWeights.code k
  swMalloc : MallocSpec rt (S - SlotWeights.frameBytes)
  mid : ∀ c : Call, c.rt = rt → c.S = S → c.X = X → WorkerTls c.Rd c.m0.dmem c.X → MidH c
  layer : ProveLayerSpec rt S X pl
  «open» : OpenKSpec rt (S - 32) X
  spanDrop : SpanDropSpec rt S

variable [Host] {k : Nat} {c : Call}

/-- `c125` to `c144`: the second copy, or none. -/
theorem to_144_of_125 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c125 (P124 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c144 (P143 c) g' st') st :=
  (c125_step hp he hmc hA).bind fun _ h ↦ h.elim (fun ⟨_, h⟩ ↦ c143_step hp he h) fun h ↦ .done _ h

/-- **The copies** (`c104` to `c144`): the point's and the segment's, each when its length is
positive. -/
theorem to_144 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c104 (P104 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c144 (P143 c) g' st') st :=
  (c104_step hp he hmc hA).bind fun _ h ↦ h.elim
    (fun ⟨_, h⟩ ↦ (c124_step he hp h).bind fun _ ⟨_, h⟩ ↦ to_144_of_125 hp he hmc h)
    fun ⟨_, h⟩ ↦ to_144_of_125 hp he hmc h

/-- `c170` to `c199`: the weights' clone. -/
theorem to_199_of_170 (hp : Placed WitnessProve.code k) (he : Entry c)
    (hmal : MallocSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c170 (P170 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c199 (P199 c) g' st') st :=
  (c170_step hp he hmal hA).bind fun _ h ↦ by
    rcases h with h | ⟨_, h⟩ | h
    · exact .done _ (.inl h)
    · exact (c181_step hp he h).bind fun _ h ↦ c182_step hp he hmal h
    · exact .done _ (.inr h)

/-- **The claim's clone and its `mu` table** (`c144` to `c207`), or a stop. -/
theorem to_207 (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hmc : MemcpySpec c.S)
    (hfd : ∀ r, Spec (Kraken.label! fillDblSym) (FillDblPre r) (FillDblPost r)) (hdk : DfKept)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c144 (P143 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c207 (P207 c) g' st') st := by
  have h199 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k c.m0 2008 (Out c) NoH c199 (P199 c) g st → Eventually (step1 Host.exe)
        (fun st' ↦ AtStop st' ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c207 (P207 c) g' st') st :=
    fun h ↦ c199_step hp he hfd hdk h
  refine (c144_step hp he hmal hA).bind fun _ h ↦ h.elim (fun ⟨_, h⟩ ↦ ?_) fun ⟨_, h⟩ ↦ ?_
  · refine (c156_step hp he hmc h).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ ?_
    refine (c163_step hp he h).bind fun _ ⟨_, h⟩ ↦ ?_
    exact (to_199_of_170 hp he hmal h).bind fun _ h ↦
      h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ h199 h
  · exact (to_199_of_170 hp he hmal h).bind fun _ h ↦
      h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ h199 h

/-- **`Witness::prove` meets its contract** for the layer prover `pl`, under the callees'
contracts `ProveH`. -/
theorem prove_spec {rt : Runtime} {S Sc : Nat} {X : Disp}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    (hp : Placed WitnessProve.code k) (H : ProveH rt S Sc X pl) : ProveSpec rt S X Sc pl := by
  intro σ lines Rd w committed output sp pf os h m hpre
  let c : Call := ⟨rt, S, σ, X, Sc, lines, Rd, w, committed, output, sp, pf, os, h, m⟩
  have he : Entry c := hpre
  obtain ⟨k2, hsp⟩ := H.swPlaced
  have hfb : SlotWeights.frameBytes ≤ S := by
    have := he.eqStack
    show SlotWeights.frameBytes ≤ c.S
    omega
  have hfree' : FreeSpec rt (S - SlotWeights.frameBytes + SlotWeights.frameBytes) := by
    rw [Nat.sub_add_cancel hfb]; exact H.free
  have hsw : ∀ σ lines D pp wp, SlotWeights.SwSpec c.rt (c.S - SlotWeights.frameBytes) c.Sc σ c.X
      lines D (shM c) (firstM c) pp wp 1 ((shM c).segments - 1) := fun σ lines D pp wp ↦
    SlotWeights.sw_spec hsp H.eqTable H.swMalloc hfree' σ lines D (shM c) (firstM c) pp wp 1 _
  have hmid : MidH c := H.mid c rfl rfl rfl he.wtls
  rw [show Kraken.label! proveSym = Host.addrOf k by
    rw [show proveSym = WitnessProve.entryLabel from rfl, hp.label WitnessProve.entry_at,
      show WitnessProve.entryOffset = 0 from rfl, Nat.add_zero]]
  refine (to_seg hp he H.sampleVec).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inr h))
    fun ⟨_, h⟩ ↦ ?_
  refine (c64_step hp he H.malloc h).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inr h))
    fun ⟨_, h⟩ ↦ ?_
  refine (c94_step hp he h).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h⟩ ↦ ?_
  refine (to_144 hp he H.memcpy h).bind fun _ ⟨_, h⟩ ↦ ?_
  refine (to_207 hp he H.malloc H.memcpy H.fillDbl H.dfKept h).bind fun _ h ↦
    h.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h⟩ ↦ ?_
  refine (c207_to_267 hp he H.memcpy H.free H.eqTable hsw h).bind fun _ h ↦
    h.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h⟩ ↦ ?_
  refine (mid_267_1658_of (pl := pl) hp he hmid h).bind fun _ h ↦
    h.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h⟩ ↦ ?_
  exact (mid_to_return hp he H.eqTable H.free H.malloc H.memcpy H.rustAlloc H.rustAllocZeroed
    H.layer H.open H.spanDrop h).mono fun _ h ↦ h

end

#guard_axioms prove_spec

end ProverX64V3Clmul.KeccakGkr.Prove
