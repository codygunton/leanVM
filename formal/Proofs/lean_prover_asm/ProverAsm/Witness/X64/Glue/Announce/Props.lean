module

public import ProverAsm.Witness.X64.Glue.Announce.Near

/-!
# The facts at the announce chain's cuts

- `P0` at `c0`: the direction flag clear, the ghosts' meanings (`Base`), the runtime and the pool as at the entry;
- `P1r` at `cD1r`: and the state's words the seed's `duplex` left, those of `Transcript.seeded`'s state; `P1` at
  `cD1`: their capacity's lanes (`Sp1`);
- `RtB`: the runtime at some state, the pool set up, memory changed only in `Chg`, the proof's block (if any) the
  only new live block, of `Old` bytes (owned by the runtime at the entry or not data memory then); `Rt0`: before
  the first `do_reserve_and_handle`, at the entry's state with the proof's `Vec` empty; `RtN`: from it on, the
  proof's `Vec` capacity ghost 50 and pointer ghost 21;
- `PR j` at `cR j`: and from the first `do_reserve_and_handle` on, the runtime at a later state (`RtN`), the proof's
  first `j - 1` scalars with room for one more (`Prf`), from the fifth scalar the fifth `duplex`'s lanes (`Sp2`);
  `PM j` at `cM j`: and the slot (ghost 20) the block's `24 (j - 1)` bytes on;
- `PD2r`, `PD2` at `cD2r`, `cD2`: as `P1r`, `P1` for the fifth scalar's `duplex`, the proof's first four scalars;
- `PE` at `cE`: the proof's eight scalars.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Transcript
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels]

/-- A byte the runtime owned at the entry, or that was not data memory then. -/
def Old (x : Ctx) (a : BitVec 64) : Prop := x.σ.own a ∨ Unm x.m0 a

/-- **The runtime along the fragment** at `σ'` in `d`, the proof's `Vec` with capacity and pointer `h`: the
runtime's state, the pool still set up, memory changed from the entry only in `Chg`, the runtime owning only `Old`
bytes, the proof's block (if any) the only live block new since the entry, made of `Old` bytes. -/
def RtB (x : Ctx) (σ' : RtState) (h : VecHdr) (d : MachineData) : Prop :=
  RtAt x.rt σ' d.dmem ∧ PoolReady σ' x.T x.pool x.wp x.cell x.sc d.dmem ∧ SameOutside x.m0.dmem d.dmem (Chg x) ∧
    (∀ a, σ'.own a → Old x a) ∧ LiveSwap x.σ σ' [] (h.block 1) ∧
    ∀ b ∈ h.block 1, b ∉ x.σ.live ∧ ∀ i < b.2, Old x (b.1 + BitVec.ofNat 64 i)

/-- Before the first `do_reserve_and_handle`: the runtime at the entry's state, the proof's `Vec` empty. -/
def Rt0 (x : Ctx) (d : MachineData) : Prop := RtB x x.σ ⟨0, 1⟩ d

/-- The proof's block: capacity ghost 50, address ghost 21. -/
def blk (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 21, (g 50).toNat)

/-- **From the first `do_reserve_and_handle` on**: the runtime at some later state, the proof's `Vec` with
capacity ghost 50 and pointer ghost 21. -/
def RtN (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := ∃ σ' : RtState, RtB x σ' ⟨g 50, g 21⟩ d

/-- At `c0`. -/
def P0 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := d.df = false ∧ Base x g ∧ Rt0 x d

/-- The 30 ghosts from `a` are the words of a state of the sponge with lanes `K`, nothing waiting. -/
def StGhosts (a : Nat) (K : KeccakState) (g : Nat → BitVec 64) : Prop :=
  ∃ sp : List UInt64, sp.length = 3 ∧
    ∀ i < 30, g (a + i) = ((stWords sp (duplexInput ⟨K, [], none⟩) 0).getD i 0).toBitVec

/-- At `cD1r`. -/
def P1r (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Base x g ∧ Rt0 x d ∧ StGhosts 64 x.K1 g

/-- At `cD1`. -/
def P1 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Base x g ∧ Rt0 x d ∧ Sp1 x g

/-- At `cR j`. -/
def PR (x : Ctx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Base x g ∧ Sp1 x g ∧ (5 ≤ j → Sp2 x g) ∧ RtN x g d ∧ Prf x (j - 1) g d

/-- At `cM j`. -/
def PM (x : Ctx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR x j g d ∧ g 20 = g 21 + BitVec.ofNat 64 (24 * (j - 1))

/-- At `cD2r`. -/
def PD2r (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Base x g ∧ Sp1 x g ∧ RtN x g d ∧ BytesAt d.dmem (g 21) (x.proofBytes 4) ∧
    96 ≤ (g 50).toNat ∧ StGhosts 94 x.K2 g

/-- At `cD2`. -/
def PD2 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Base x g ∧ Sp1 x g ∧ Sp2 x g ∧ RtN x g d ∧ BytesAt d.dmem (g 21) (x.proofBytes 4) ∧
    96 ≤ (g 50).toNat

/-- At `cE`. -/
def PE (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Base x g ∧ Sp1 x g ∧ Sp2 x g ∧ RtN x g d ∧ BytesAt d.dmem (g 21) (x.proofBytes 8) ∧
    192 ≤ (g 50).toNat

/-- No heap part: the cuts' frames are their dirty ranges, the outer memory and what was not data memory. -/
def no : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

end

end

end ProverAsm.Witness.X64.Glue.Announce
