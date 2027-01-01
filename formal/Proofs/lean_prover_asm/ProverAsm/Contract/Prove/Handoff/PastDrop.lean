module

public import ProverAsm.Contract.Prove.Handoff.RetainedLate
import ProverAsm.Heavy

/-!
# The build's run, continued from the trace's drop (2658)

- `DropAt`: the state at 2658, with the packet, the memory that the process keeps, what stays as at 118, `LateFacts` and the model's witness;
- `PastDrop`: a stop of the build, or an end `N` of the run, which reached such a state and went on from it;
- `LateCutsOf.past`, **`fromEntry_past`**: a run with the cuts of the build goes on to `PastDrop`, if `N` is reached from each state with `DropAt`.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.DispKit (Runs)

@[expose] public section

/-- **The state `d` at 2658**, after the drop of the trace, in the build's run from `m`: the pool and the scratches are `T`, `pool`, `wp`, `sc`, the runtime is at `σd`, and `w` is the
witness that the model builds. -/
structure DropAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m cut : MachineData) (σd : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (w : ProverAsm.Model.Witness.Columns.StackWitness) (d : MachineData) : Prop where
  built : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w
  packet : PacketAt rt S σd tb tlsOff x pi a hold [] m cut T pool wp sc w d
  powers : ProgramPowersAt σd d.dmem ∧ TablesBuilt d.dmem
  retained : RetainedAt σ M m σd tb tlsOff T pool wp sc d
  late : LateFacts rt S m σd tb T pool wp sc w.q.toList d
  fixed : ∀ q, FixedByte q → d.dmem.get? q = m.dmem.get? q
  stays : StaysAt S σ M tb (buildFreed a m) m σd T pool wp sc d

/-- **The build's run from `m`, continued from 2658**: a stop of the build, where the setup of `POOL` ends in `Ep`, or the end `N` at `st`, where the run from
`m` reached a state `d` at 2658 with `DropAt`, and `st` from `d`. -/
def PastDrop [Host] (Ep : MachineState → Prop) (N : RtState → Nat → BitVec 64 → BitVec 64 → Scratches → ProverAsm.Model.Witness.Columns.StackWitness → MachineData → MachineState → Prop)
    (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (st : MachineState) : Prop :=
  BuildStopOf Ep rt k tb tlsOff m st ∨ ∃ cut σd T pool wp sc w d, DropAt rt S σ M tb tlsOff x pi hold a m cut σd T pool wp sc w d ∧
    Runs Host.exe ⟨m, Host.addrOf (k + 118)⟩ ⟨d, Host.addrOf (k + 2658)⟩ ∧ Runs Host.exe ⟨d, Host.addrOf (k + 2658)⟩ st ∧ N σd T pool wp sc w d st

/-- **`RetainedFrom` with the run continued from 2658.** -/
def PastFrom [Host] (Ep : MachineState → Prop) (N : RtState → Nat → BitVec 64 → BitVec 64 → Scratches → ProverAsm.Model.Witness.Columns.StackWitness → MachineData → MachineState → Prop)
    (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (st : MachineState) : Prop :=
  BuildRest S σ tb tlsOff a m ∧ ∃ M t, ReadyFrom Z σ0 m0 σ tb tlsOff M m ∧ BuildFrom Z σ0 m0 S σ tb M t a m ∧ PastDrop Ep N rt S k σ M tb tlsOff x pi hold a m st

end

public section

variable [Host] {Ep : MachineState → Prop} {rt : Runtime} {S k : Nat} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
  {N : RtState → Nat → BitVec 64 → BitVec 64 → Scratches → ProverAsm.Model.Witness.Columns.StackWitness → MachineData → MachineState → Prop}

/-- **From a cut of the build to `PastDrop`.** `hr`: the run from `m` reached the cut. -/
theorem LateCutsOf.past {σ : RtState} {M : BitVec 64 → Prop} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {st : MachineState}
    (h : LateCutsOf Ep rt S k σ M tb tlsOff x pi hold a m st) (hr : Runs Host.exe ⟨m, Host.addrOf (k + 118)⟩ st)
    (hN : ∀ {cut σd T pool wp sc w d}, DropAt rt S σ M tb tlsOff x pi hold a m cut σd T pool wp sc w d →
      Eventually (step1 Host.exe) (N σd T pool wp sc w d) ⟨d, Host.addrOf (k + 2658)⟩) :
    Eventually (step1 Host.exe) (PastDrop Ep N rt S k σ M tb tlsOff x pi hold a m) st := by
  rcases h with h | ⟨-, h⟩
  · exact .done _ (.inl h)
  refine (reached h).bind fun joined ⟨h, r1⟩ ↦ ?_
  rcases h with h | ⟨-, h⟩
  · exact .done _ (.inl h)
  refine (reached h).bind fun stop ⟨h, r2⟩ ↦ ?_
  rcases h with h | ⟨-, σb, T, pool, wp, sc, chunk, w, h1, h2, -, -, -, h⟩
  · exact .done _ (.inl h)
  refine (reached h).bind fun ret ⟨h, r3⟩ ↦ ?_
  rcases h with h | ⟨hpc, σd, P, hp, K, F, hf, Y⟩
  · exact .done _ (.inl (.inl h))
  obtain ⟨d, pc⟩ := ret
  obtain rfl : pc = _ := hpc
  have D : DropAt rt S σ M tb tlsOff x pi hold a m st.data σd T pool wp sc w d := ⟨⟨chunk, h1, h2⟩, P, hp, K, F, hf, Y⟩
  exact (reached (hN D)).mono fun _ h ↦ .inr ⟨_, _, _, _, _, _, _, _, D, hr.trans (r1.trans (r2.trans r3)), h.2, h.1⟩

/-- **From `prove_execution`'s cuts to the end `N`**: a state of `FromEntry` with `RetainedFrom` goes on to one with `PastFrom`. `hN` is asked at the states at 2658 of a run from a
start `m` at 118 with `Entry` and `BuildRest`. -/
theorem fromEntry_past {Block : Type} {cold : Option Nat} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)} {σ1 σ0 : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {program : ProverAsm.Model.Shim.Program}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {bl ebl kbl : List HeapBlock} {ρ κ : Nat}
    {img : MemoryImage κ} {steps : Array Step} {mx m0 : MachineData} {Z : BitVec 64 → Prop} {st : MachineState}
    (h : FromEntry cold C rt S k σ1 T pool wp cell tb sc tlsOff x program e ks bl ebl kbl ρ img steps mx
      (RetainedFromOf Ep Z σ0 m0 rt (S + 8) k · tb tlsOff x (reg mx .r8) · · ·) st)
    (hN : ∀ {σ hold a m M cut σd T pool wp sc w d}, Entry rt (S + 8) σ tb tlsOff x (reg mx .r8) img steps hold a m → BuildRest (S + 8) σ tb tlsOff a m →
      DropAt rt (S + 8) σ M tb tlsOff x (reg mx .r8) hold a m cut σd T pool wp sc w d →
      Eventually (step1 Host.exe) (N σd T pool wp sc w d) ⟨d, Host.addrOf (k + 2658)⟩) :
    Eventually (step1 Host.exe) (FromEntry cold C rt S k σ1 T pool wp cell tb sc tlsOff x program e ks bl ebl kbl ρ img steps mx
      (PastFrom Ep N Z σ0 m0 rt (S + 8) k · tb tlsOff x (reg mx .r8) · · ·)) st := by
  cases h with
  | build d m1 σ' a runs at_ entry cut =>
    obtain ⟨⟨-, hr⟩, R, M, t, hM, hB, hx⟩ := cut
    exact ((hx.late entry R (Nat.le_add_left _ _)).past hr (hN entry R)).mono fun _ hx ↦ .build d m1 σ' a runs at_ entry ⟨R, M, t, hM, hB, hx⟩
  | front err => exact .done _ (.front err)
  | layout d runs h69 stop => exact .done _ (.layout d runs h69 stop)

end

#guard_axioms LateCutsOf.past
#guard_axioms fromEntry_past

end ProverAsm.Contract.Prove.Handoff
