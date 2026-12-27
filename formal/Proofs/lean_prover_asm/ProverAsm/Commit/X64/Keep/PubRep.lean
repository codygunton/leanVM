module

public import ProverAsm.Commit.X64.Keep.SameInv
public import ProverAsm.Commit.X64.Keep.SegPub

/-!
# The representation without the flags' publication gives the one with it

`readRep` (`Keep/SameRep.lean`) represents the model's state by the run invariant `MQ`, `readPRep` (`Keep/SegPub.lean`)
by `MQP`, which also allows memory with the flags allocated and no block begun. The rest of the two is the same.

- `samePRep_of_same`, `readPRep_of_rep`: the first gives the second, for the same memory and state.
- `first_prep`: so the machine's memory at `transform`'s first call represents the model's first state in the form that
  `claim_pstep_read` takes.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **A representation without the publication is one with it.** -/
theorem samePRep_of_same {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s :=
  let ⟨⟨hi, d0, x, hR, hq⟩, h⟩ := h
  ⟨⟨hi, d0, x, .inl hR, hq⟩, h⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **`readRep` gives `readPRep`**, at each window, for the same memory and model state. -/
theorem readPRep_of_rep {w : Nat} {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : readRep cx σ0 T sc lanes m0 pin w M s) : readPRep cx σ0 T sc lanes m0 pin w M s :=
  samePRep_of_same h

/-- **The machine's memory at `transform`'s first call represents the model's first state**, the publication apart
(`first_rep`). -/
theorem first_prep {k : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) (hX : ReadStatics cell) (hcx : KeepCtx cx T lanes m0 msg)
    {s : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) (a : BitVec 64) :
    readPRep cx σ0 T sc lanes m0 pin (2 ^ pin.b) s.data.dmem (s.data.dmem, l0) :=
  readPRep_of_rep (first_rep h hS hR hG hX hcx hs a)

end

end

#guard_axioms samePRep_of_same
#guard_axioms readPRep_of_rep
#guard_axioms first_prep

end ProverAsm.Commit.X64.Keep
