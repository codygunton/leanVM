module

public import ProverAsm.Commit.X64.Keep.PubClimb
public import ProverAsm.Commit.X64.Keep.PubSets
import ProverAsm.Heavy

/-!
# The counters are atomic words

`SinkCodeSteps` takes a list `L d` of the words that the claims access by atomic instructions, and `L d` must be aligned
in each memory `d`. The words of the Merkle sink are the flags and the counters (`sinkL`).

- `ctrWords`: the words of all counters, from the pins. `ctrWords_mem`: each counter of the builder is one of them. This
  is the premise `hLc` of `sinkAt2_segXN` and `sinkAtX_segN`.
- `ctrWords_aligned`: they are aligned. `calloc` hands out each level's counters, `new`'s contract keeps that they are
  aligned (`NewPostAligned`), and the pins' entry has it (`BuilderKe`).
- `sinkL_ctr`, `sinkL_ctr_aligned`: the same for `sinkL` with these words.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-- **The words of the counters**: eight bytes for each unit of each level. -/
def ctrWords (m0 : MachineData) (pin : JPins) : List (BitVec 64 × Nat) :=
  (List.range (Nat.log2 (2 ^ codeLogOf m0) + 1)).flatMap fun j ↦
    (List.range ((2 ^ codeLogOf m0 >>> j + unitSize - 1) / unitSize)).map fun u ↦
      (unitAddr (fun j => pin.ups.getD j 0) j u, 8)

/-- Each counter of the builder is one of the words. -/
theorem ctrWords_mem {m0 : MachineData} {pin : JPins} {j u : Nat} (h : InUnits (2 ^ codeLogOf m0) j u) :
    (unitAddr (fun j => pin.ups.getD j 0) j u, 8) ∈ ctrWords m0 pin :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le h.1),
    List.mem_map.mpr ⟨u, List.mem_range.mpr h.2, rfl⟩⟩

/-- Each of the words is a counter of the builder. -/
theorem ctrWords_unit {m0 : MachineData} {pin : JPins} {x : BitVec 64 × Nat} (h : x ∈ ctrWords m0 pin) :
    ∃ j u, InUnits (2 ^ codeLogOf m0) j u ∧ x = (unitAddr (fun j => pin.ups.getD j 0) j u, 8) := by
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact ⟨j, u, ⟨Nat.le_of_lt_succ (List.mem_range.mp hj), List.mem_range.mp hu⟩, rfl⟩

/-- `sinkL` with these words holds each counter, in each memory. -/
theorem sinkL_ctr {m0 : MachineData} {pin : JPins} (d : DataMem) (j u : Nat) (h : InUnits (2 ^ codeLogOf m0) j u) :
    (unitAddr (fun j => pin.ups.getD j 0) j u, 8) ∈ sinkL m0 (ctrWords m0 pin) d :=
  List.mem_append_right _ (ctrWords_mem h)

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The words of the counters are aligned.** -/
theorem ctrWords_aligned {σ : RtState} {d : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) : AlignedWords (ctrWords m0 pin) := by
  intro x hx
  obtain ⟨j, u, hju, rfl⟩ := ctrWords_unit hx
  refine ⟨.inr (.inr (.inr rfl)), ?_⟩
  obtain ⟨hlen, hget⟩ := ups_of_pin hps
  have hj : j < pin.ups.length := by rw [hlen]; exact Nat.lt_succ_of_le hju.1
  have h1 : (pin.ups.getD j 0).toNat % 8 = 0 := by
    have e : pin.ups.getD j 0 = pin.ups[j] := hget j hj
    rw [e]
    exact hps.2.2.1.2.2.2 _ (List.getElem_mem hj)
  show (pin.ups.getD j 0 + BitVec.ofNat 64 (8 * u)).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The words of the sink are aligned in each memory.** -/
theorem sinkL_ctr_aligned {σ : RtState} {d' : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d') (d : DataMem) :
    AlignedWords (sinkL m0 (ctrWords m0 pin) d) :=
  sinkL_aligned (ctrWords_aligned hps) d

end

end

#guard_axioms ctrWords_mem
#guard_axioms ctrWords_aligned
#guard_axioms sinkL_ctr
#guard_axioms sinkL_ctr_aligned

end ProverAsm.Commit.X64.Keep
