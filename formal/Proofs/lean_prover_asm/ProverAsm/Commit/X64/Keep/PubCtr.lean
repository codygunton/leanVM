module

public import ProverAsm.Commit.X64.Keep.PubClimb
public import ProverAsm.Commit.X64.Keep.PubSets
import ProverAsm.Heavy

/-!
# The counters are atomic words

`SinkCodeSteps` takes a list `L d` of the words that the claims access by atomic instructions, and `L d` must be aligned
in each memory `d`. The words of the Merkle sink are the flags and the counters (`sinkL`).

- `ctrWords`: the words of all counters, from the pins. `ctrWords_mem`: each counter of the builder is one of them. This
  is the premise `hLc` of `sinkAt2_segX` and `sinkAtX_seg`.
- `ctrWords_aligned`: they are aligned. `calloc` hands out each level's counters, `new`'s contract keeps that they are
  aligned (`NewPost`), and the pins' entry has it (`BuilderKe`).
- `sinkL_ctr`, `sinkL_ctr_aligned`: the same for `sinkL` with these words.
- `sinkAt2_segL`, `sinkAtX_segL`: the field `seg` from boundary `2` on for that list, with no premise about the words.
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

/-- **The field `seg` at boundary `2`** for the words `sinkL` (`sinkAt2_segX`). -/
theorem sinkAt2_segL {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {c : Claim} {i : Nat}
    {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hRd : ∀ q, arriveRd Ss m0 pin (callRows cx m0 msg pin w i).length m q → Rd q)
    (hWr : ∀ q, arriveWr Ss m0 pin m q → Wr q) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (2 + 1 < segs.length ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) st₁ s') st :=
  sinkAt2_segX (L := sinkL m0 (ctrWords m0 pin)) hpa hpq h hS hRI hps hcx hfa hSs sinkL_ctr h2 hsees hbl hleaf hSl hSc
    hb hHM hS0 hRd hWr

/-- **The field `seg` at each boundary from `3` on** for the words `sinkL` (`sinkAtX_seg`). -/
theorem sinkAtX_segL {ka kq b : Nat} (hb3 : 3 ≤ b)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {c : Claim} {i : Nat} {m : MachineData}
    {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (hx : SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m b st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hRd : ∀ q, climbRd Ss m0 pin m q → Rd q) (hWr : ∀ q, arriveWr Ss m0 pin m q → Wr q) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD b []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < segs.length ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) st₁ s') st :=
  sinkAtX_seg (L := sinkL m0 (ctrWords m0 pin)) hb3 hpa hpq h hS hRI hps hcx hfa sinkL_ctr hx hsees hSc hb hHM hS0
    hRd hWr

end

end

#guard_axioms ctrWords_mem
#guard_axioms ctrWords_aligned
#guard_axioms sinkL_ctr
#guard_axioms sinkL_ctr_aligned
#guard_axioms sinkAt2_segL
#guard_axioms sinkAtX_segL

end ProverAsm.Commit.X64.Keep
