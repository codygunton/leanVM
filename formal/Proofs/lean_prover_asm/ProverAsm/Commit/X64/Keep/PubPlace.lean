module

public import ProverAsm.Commit.X64.Keep.PubOff
public import ProverAsm.Commit.X64.Keep.PubRet
public import ProverAsm.Runtime.SegKept
import ProverAsm.Heavy

/-!
# The place of the model's flags at the boundaries of a sink call

The field `excl` needs two facts that the boundaries `SinkAt0`, `SinkAt1`, `SinkAt2`, `SinkAt3` and `SinkRet` do not
hold: the call's stack is off the hole, and the model's flags are at `a` or in the machine's block (`FlagsPlace`).
`HoleAt` is a boundary with these two facts. Its representation is `readPRepAt`.

- `HoleAt.stable`: the field `stable`, from that of the boundary.

Not here: the segments from boundary `2` on.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-- **The boundary `B` of the call entered at `m`, with the call's stack off the hole and the model's flags at `a` or in
the machine's block.** -/
structure HoleAt (P : Place) (a : BitVec 64) (Ss : Nat) (m : MachineData)
    (B : MachineState → DataMem × (Claim → MLoc) → Prop) (st : MachineState) (s : DataMem × (Claim → MLoc)) :
    Prop where
  base : B st s
  off : ∀ q, scratchRet m Ss q → ¬ InHole q
  place : FlagsPlace P.hdr a st.data.dmem s

section
variable [Host]

/-- The model's state after segment `b` of block `i`'s call. -/
noncomputable abbrev segTo (cx : Ctx) (P : Place)
    (a : BitVec 64) (w : Nat) (c : Claim) (i b : Nat) (s : DataMem × (Claim → MLoc)) :
    DataMem × (Claim → MLoc) :=
  runSteps (((pSegs cx P.hdr P.np P.uptr (2 ^ P.N)
    P.cut P.Arena (fun _ ↦ a) (winTask cx P w) c i).getD b []).map
      (liftStep c)) s

/-- The number of segments of block `i`'s call. -/
noncomputable abbrev segCount (cx : Ctx) (P : Place)
    (a : BitVec 64) (w : Nat) (c : Claim) (i : Nat) : Nat :=
  (pSegs cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
    P.Arena (fun _ ↦ a) (winTask cx P w) c i).length

end

/-! ## The segments' steps are the claim's -/

theorem mem_flatten_getD {α : Type} {L : List (List α)} {b : Nat} {f : α} (h : f ∈ L.getD b []) : f ∈ L.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hb : L[b]? with
  | none => rw [hb] at h; exact absurd h List.not_mem_nil
  | some l => rw [hb] at h; exact List.mem_flatten.mpr ⟨l, List.mem_of_getElem? hb, h⟩

theorem pSegs_sub {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
    {fa : DataMem → BitVec 64} {first0 : Nat} {c : Claim} {i b : Nat} (hlo : c.start ≤ i) (hhi : i < c.stop)
    {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f ∈ (pSegs cx p base uptr N cut Arena fa first0 c i).getD b []) :
    f ∈ pSteps cx p base uptr N cut Arena fa first0 c := by
  rw [pSplit cx p base uptr N cut Arena fa first0 c]
  refine List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hlo, by omega⟩, ?_⟩
  rw [← pFlat cx p base uptr N cut Arena fa first0 c i]
  exact mem_flatten_getD hf

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {P : Place} {lanes : Nat} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-! ## The header -/

/-- The nodes' buffer has no byte of the header. -/
theorem nodes_not_hdr (h : P.Ok)
    {q : BitVec 64}
    (hq : InRange P.np (32 * ((2 * 2 ^ P.N) >>> P.cut - 1)) q) :
    ¬ Hdr P.hdr q := by
  rintro ⟨j, hj, rfl⟩
  obtain ⟨_, -, -, -, -, hnw, hap⟩ := h.inv
  unfold merkleRegions at hnw hap
  have hw0 := hnw _ List.mem_cons_self
  have hw1 := hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨h0r, -⟩ := List.pairwise_cons.mp hap
  exact not_inRange_both (h0r _ List.mem_cons_self) hw0 hw1 (ProverAsm.Runtime.inRange_add hj) hq

/-- The words `sinkL` of a memory with the header of `D` have no byte of the header, once `D` has the flags. -/
theorem sinkL_not_hdr (h : P.Ok)
    {C : List (BitVec 64 × Nat)}
    (hC : ∀ q, InWords C q →
      InBuilder P.np P.uptr (2 ^ P.N) P.cut q) {D d : DataMem}
    {s : DataMem × (Claim → MLoc)} (hrep : P.readPRep cx w D s)
    (hd : ∀ q, Hdr P.hdr q → d.get? q = D.get? q) {x : BitVec 64 × Nat} (hx : x ∈ sinkL P C d)
    {q : BitVec 64} (hq : InRange x.1 x.2 q) : ¬ Hdr P.hdr q := by
  rintro ⟨j, hj, e⟩
  have hL := h.layout
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rw [merkleHeap_hdr D d hd] at hb
    obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb
    have hf := (samePRep_flags hL hrep ho).1.2 t (List.mem_range.mp ht)
    have e1 : q = flagsPtr P.hdr D + BitVec.ofNat 64 t := eq_of_sub_lt_one hq
    rw [← e1, e] at hf
    exact (hL.hdr j hj).2.1 hf
  · have hb := hC q ⟨x, hx, hq⟩
    rw [e] at hb
    exact (hL.hdr j hj).1 hb

/-! ## The fields for a boundary with the two facts -/

variable {m : MachineData} {B B' : MachineState → DataMem × (Claim → MLoc) → Prop} {st : MachineState}
  {s : DataMem × (Claim → MLoc)}

/-- **The field `stable`** with the place, from the boundary's: the new memory's representation has the place. -/
theorem HoleAt.stable (hH : HoleAt P a Ss m B st s) {M' : DataMem} {s' : DataMem × (Claim → MLoc)}
    (hM : readPRepAt cx P a w M' s')
    (hB : P.readPRep cx w M' s' → B ⟨{ st.data with dmem := M' }, st.pc⟩ s') :
    HoleAt P a Ss m B ⟨{ st.data with dmem := M' }, st.pc⟩ s' :=
  ⟨hB hM.1, hH.off, hM.2⟩

end

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {P : Place} {lanes : Nat} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-! ## The later boundaries -/

/-- A call's stack off the job's bytes has no byte of the header. -/
theorem hdr_not_stack {m : MachineData} (hsJ : ∀ q, scratchRet m Ss q → ¬ P.readJ q) {q : BitVec 64}
    (hq : Hdr P.hdr q) : ¬ scratchRet m Ss q := fun hs ↦ by
  obtain ⟨j, hj, rfl⟩ := hq
  exact hsJ _ hs (readJ_header j hj)

/-- Boundary `2` has them too. -/
theorem SinkAt2.stack {ka : Nat} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss P cx a ka w c i m st s) :
    (∀ q, scratchRet m Ss q → ¬ P.readJ q) ∧ c.start ≤ i ∧ i < c.stop := by
  obtain ⟨s₁, h0, -⟩ := h2.claimed
  obtain ⟨σ, ⟨-, -, -, -, -, -, -, hsJ, -⟩, -⟩ := h0.call
  exact ⟨hsJ, h0.lo, h0.hi⟩

end

end

end ProverAsm.Commit.X64.Keep
