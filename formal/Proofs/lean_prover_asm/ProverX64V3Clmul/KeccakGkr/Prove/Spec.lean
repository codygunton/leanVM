module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidRun
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ComposeRest
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsStretch
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsStretch
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueStretch
import ProverAsm.Heavy

/-!
# `Witness::prove` from its entry to its return (x86-64)

`prove_ends`: under the callees' contracts `ProveNeeds`, each for this one call, the run returns (`Done`) or is at a refused allocation (`Refused`). Its parts, each a
theorem of its own module:

| from | to | theorem |
| --- | --- | --- |
| the entry | `c64`, the segment sampled | `to_seg` |
| `c64` | `c104`, the point | `c64_step`, `c94_step` |
| `c104` | `c144`, the copies | `to_144` |
| `c144` | `c207`, the claim's clone and its `mu` table | `to_207` |
| `c207` | `c267`, `slot_weights` | `c207_to_267` |
| `c267` | `c1658`, the sums | `mid_of_dispatches` |
| `c1658` | the return, the layers and `open` | `mid_to_return` |
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillDbl (FillDblPre FillDblPost)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **What the run of the call `c` takes**: the facts of the call that its precondition does not say (`fit`), the linked file in memory (`image`), and the contracts of the
functions that it calls, for the layer prover `pl`. -/
structure ProveNeeds [Host] (c : Call) (pl : LayerProver) : Prop where
  fit : Fit c
  image : EntryImage c
  sampleVec : ProverAsm.Transcript.X64Tier.SampleVec.CallSpec c.rt c.S
  malloc : MallocSpec c.rt c.S
  memcpy : MemcpySpec c.rt c.S
  free : FreeSpec c.rt c.S
  rustAlloc : RustAllocSpec c.rt c.S
  rustAllocZeroed : RustAllocZeroedSpec c.rt c.S
  fillDbl : ∀ r, Spec (Kraken.label! fillDblSym) (FillDblPre r) (fun m m' ↦ FillDblPost r m m' ∧ m'.df = m.df)
  eqTable : Mle.EqTab.EqTableIn AllocAbort c.rt c.Sc c.X
  slotWeights : SwSeg c
  scans : ScanH c
  duplex : DuplexSpec
  reserve : ProverAsm.Runtime.X64.ReserveFs.ReserveStop True c.rt c.S
  folds : FoldsNeed c
  sums : SumsH c
  value : ValueH c
  layer : LayerAt c pl
  «open» : OpenAt c pl
  spanDrop : SpanDropSpec c.rt c.S

end

public section

variable [Host] {k : Nat} {c : Call}

/-- `c125` to `c144`: the second copy, or none. -/
theorem to_144_of_125 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c125 (P124 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c144 (P143 c) g' st' (rtRel (RelC c))) st :=
  (c125_step hp he hmc hA).bind fun _ h ↦ h.elim (fun ⟨_, h⟩ ↦ c143_step hp he h) fun h ↦ .done _ h

/-- **The copies** (`c104` to `c144`): the point's and the segment's, each when its length is
positive. -/
theorem to_144 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c104 (P104 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c144 (P143 c) g' st' (rtRel (RelC c))) st :=
  (c104_step hp he hmc hA).bind fun _ h ↦ h.elim
    (fun ⟨_, h⟩ ↦ (c124_step he hp h).bind fun _ ⟨_, h⟩ ↦ to_144_of_125 hp he hmc h)
    fun ⟨_, h⟩ ↦ to_144_of_125 hp he hmc h

/-- `c170` to `c199`, from a state `s`: the `mu` table's `malloc` after the third division. -/
theorem to_199_of_170 (hp : Placed WitnessProve.code k) (he : Entry c) (hF : Fit c)
    (hmal : MallocSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c170 (P170 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Back k c (Out c) st "malloc" c199 (P199 c)) st :=
  (eventually_reaches (c170_step hp he hF hmal hA)).bind fun _ ⟨h, hr⟩ ↦ h.elim
    (fun ⟨_, h⟩ ↦ (eventually_reaches (c181_step hp he h)).bind fun _ ⟨h, hr2⟩ ↦
      (c182_step hp he hF hmal h).mono fun _ h ↦ ⟨h.1.up (hr.trans hr2), h.2⟩)
    fun h ↦ .done _ h

/-- **The claim's clone and its `mu` table** (`c144` to `c207`), or a refused allocation. -/
theorem to_207 (hp : Placed WitnessProve.code k) (he : Entry c) (hF : Fit c) (hmal : MallocSpec c.rt c.S)
    (hmc : MemcpySpec c.rt c.S)
    (hfd : ∀ r, Spec (Kraken.label! fillDblSym) (FillDblPre r) (fun m m' ↦ FillDblPost r m m' ∧ m'.df = m.df))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c144 (P143 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ Refused k st st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c207 (P207 c) g' st' (rtRel (RelC c))) st := by
  have h170 : ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k c.m0 2008 (Out c) NoH c170 (P170 c) g st (rtRel (RelC c)) → Eventually (step1 Host.exe)
        (fun st' ↦ Refused k st st' ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c207 (P207 c) g' st' (rtRel (RelC c))) st :=
    fun h ↦ back_then ret199 (to_199_of_170 hp he hF hmal h) fun _ _ h ↦ c199_step hp he hfd h
  refine (eventually_reaches (c144_step hp he hmal hA)).bind fun _ ⟨h, hr⟩ ↦ h.elim (fun hb ↦ ?_)
    fun ⟨_, h⟩ ↦ (h170 h).mono fun _ ↦ Or.imp_left (·.up hr)
  refine (eventually_reaches (back_go ret156 hb fun _ h ↦ c156_step hp he hmc h)).bind fun _ ⟨h, hr2⟩ ↦
    h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ ?_
  exact (thenRun (c163_step hp he h) fun _ ⟨_, h⟩ ↦ h170 h).mono fun _ ↦ Or.imp_left (·.up (hr.trans hr2))

/-- **From the entry of `Witness::prove` to its return**, for the layer prover `pl`: it returns with the model's run, or an allocation was refused. -/
theorem prove_ends {pl : LayerProver} (hp : Placed WitnessProve.code k) (he : Entry c) (H : ProveNeeds c pl) :
    Eventually (step1 Host.exe) (fun st ↦ Refused k ⟨c.m0, Host.addrOf k⟩ st ∨ Done c pl st) ⟨c.m0, Host.addrOf k⟩ :=
  andThen (to_seg hp he H.sampleVec) fun _ ⟨_, h⟩ ↦
    andThen (back_then ret94 (c64_step hp he H.malloc h) fun _ _ h ↦ c94_step hp he h) fun _ ⟨_, h⟩ ↦
    thenRun (to_144 hp he H.memcpy h) fun _ ⟨_, h⟩ ↦
    andThen (to_207 hp he H.fit H.malloc H.memcpy H.fillDbl h) fun _ ⟨_, h⟩ ↦
    andThen (c207_to_267 hp he H.memcpy H.free H.eqTable H.slotWeights h) fun _ ⟨_, h⟩ ↦
    andThen (mid_of_dispatches (H := fun c ↦ MidH c ∧ FoldsNeed c ∧ SumsH c ∧ ValueH c) (pl := pl) (fun _ h ↦ h.1)
      (folds_702_883.of_imp fun _ (h : MidH _ ∧ FoldsNeed _ ∧ SumsH _ ∧ ValueH _) ↦ h.2.1) (sums_883_1239.of_imp fun _ (h : MidH _ ∧ FoldsNeed _ ∧ SumsH _ ∧ ValueH _) ↦ h.2.2.1) (value_1239_1590.of_imp fun _ (h : MidH _ ∧ FoldsNeed _ ∧ SumsH _ ∧ ValueH _) ↦ h.2.2.2) hp he
      ⟨⟨H.scans, H.free, H.duplex, H.reserve, H.fit⟩, H.folds, H.sums, H.value⟩ h) fun _ ⟨_, h⟩ ↦
    mid_to_return hp he H.image H.eqTable H.free H.malloc H.memcpy H.rustAlloc H.rustAllocZeroed H.layer H.open H.spanDrop h

end

#guard_axioms prove_ends

end ProverX64V3Clmul.KeccakGkr.Prove
