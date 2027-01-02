module

public import ProverX64V3Clmul.Shim.Main
public import ProverAsm.Commit.X64.Keep.ImageSource
import ProverAsm.Heavy

/-!
# The end statements' premises and the loaded image: an unproved implication

No theorem of the package takes `EntryPre` and `placed` to `ImageAt`. This module shows which bytes `EntryPre` leaves
open. It does not say that an end statement is false, and it says nothing about a run from a changed start.

`EntryPre` (`Bridge/ProverAsm/Statement/Prove.lean`) constrains only some bytes of the entry's data memory:
`EntryReads`. These are the input, the output, the stack, the runtime's memory, its live heap blocks and its GOT slots.
Beside them it asks that the hole is not mapped.

- `entryPre_congr`: `EntryPre` holds again in each memory that agrees on these bytes and leaves the hole unmapped.
- `entryPre_erase`, `entryPre_insert`: so any other byte can be taken away, or changed.
- `table_open`: from a start with `EntryPre` where a byte of `ZERO_STATE` is no such byte, a start with `EntryPre` where
  `ImageAt` is false. `placed` speaks of the host only, so it is the same for both.
- `index_open`: the same with `SCRATCH`'s `tls_index`, its offset word not `0`.
- `reads_of_supply`: so, if the end statements' premises gave `ImageAt`, each byte of `ZERO_STATE` would be one of
  `EntryReads` in each start.

These theorems transform a given start. No witness of `EntryPre` is in the package (`ProverAsm/Witness/EntryAbi.lean`).
-/

namespace ProverX64V3Clmul.Shim.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Commit.Merkle (zeroStateTable absorbTables)
open ProverAsm.Commit.X64.Keep (ImageAt)

@[expose] public section

/-! ## Memory with one byte changed -/

section
variable {d : DataMem} {p q : BitVec 64}

theorem get?_erase_ne (h : p ≠ q) : (d.erase q).get? p = d.get? p := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, ← Std.ExtHashMap.get?_eq_getElem?]
  exact ite_eq_right fun he => h (beq_iff_eq.mp he).symm

theorem get?_erase_self : (d.erase q).get? q = none := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self]

theorem get?_insert_ne {b : UInt8} (h : p ≠ q) : (d.insert q b).get? p = d.get? p := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?]
  exact ite_eq_right fun he => h (beq_iff_eq.mp he).symm

theorem get?_insert_self {b : UInt8} : (d.insert q b).get? q = some b := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert_self]

end

/-! ## The bytes that `EntryPre` reads -/

/-- **The bytes of data memory that `EntryPre` constrains** at the state `m`, the runtime at `σ`: the input's areas `R`,
the output's struct and buffer, the entry's stack and the runtime's with the return address, the runtime's memory, its
live heap blocks and its GOT slots. -/
def EntryReads [Kraken.Labels] (S stackSize unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat)
    (σ : RtState) (m : MachineData) (p : BitVec 64) : Prop :=
  R p ∨ InRange (reg m .rsi) 32 p ∨ InRange buf (unit * cap) p ∨ scratchRet m stackSize p ∨ scratchRet m S p ∨
    σ.own p ∨ (∃ b ∈ σ.live, InRange b.1 b.2 p) ∨ ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 p

/-- The output's struct and buffer in memory that agrees on them. -/
theorem outputAt_congr {d d' : DataMem} {outp buf : BitVec 64} {cap unit : Nat} (h : OutputAt d outp buf cap unit)
    (ho : ∀ p, InRange outp 32 p → d'.get? p = d.get? p)
    (hb : ∀ p, InRange buf (unit * cap) p → d'.get? p = d.get? p) : OutputAt d' outp buf cap unit := by
  obtain ⟨h1, h2, hw, hm, hbf⟩ := h
  have hk : ∀ j i, j + i < 32 → d'.get? (outp + BitVec.ofNat 64 j + BitVec.ofNat 64 i) =
      d.get? (outp + BitVec.ofNat 64 j + BitVec.ofNat 64 i) := fun j i hj => by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ho _ (ProverAsm.Runtime.inRange_add hj)
  refine ⟨h1, h2, ⟨hw.1, fun i hi => ⟨(hw.2 i hi).1, fun j hj => ?_, (hw.2 i hi).2.2⟩⟩, fun i hi => ?_, fun hc => ?_⟩
  · have hi2 : i < 2 := by simpa using hi
    have hj8 : j < 8 := by simpa [leBytes] using hj
    exact (hk (8 * i) j (by omega)).trans ((hw.2 i hi).2.1 j hj)
  · show (d'.get? (outp + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)).isSome
    rw [hk 16 i (by omega)]
    exact hm i hi
  · obtain ⟨b1, b2, b3, b4⟩ := hbf hc
    refine ⟨b1, b2, fun i hi => ?_, b4⟩
    rw [hb _ (ProverAsm.Runtime.inRange_add hi)]
    exact b3 i hi

/-- The return address's bytes are of the stack with the return address. -/
theorem ret_scratchRet {m : MachineData} {n i : Nat} (hi : i < 8) : scratchRet m n (rspOf m + BitVec.ofNat 64 i) := by
  have e : rspOf m + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 n + BitVec.ofNat 64 (n + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [e]
  exact ProverAsm.Runtime.inRange_add (by omega)

section
variable [Host] {S Sw stackSize unit : Nat} {x : Input} {R own : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
  {m : MachineData} {retAddr : Int64}

/-- **`EntryPre` in other memory**: for the runtime state `σ` of the premise, it holds in each memory that agrees on
`EntryReads` and leaves the hole unmapped. -/
theorem entryPre_congr (h : EntryPre S Sw stackSize unit x R own buf cap m retAddr) :
    ∃ σ : RtState, σ.own = own ∧ ∀ d' : DataMem,
      (∀ p, EntryReads S stackSize unit R buf cap σ m p → d'.get? p = m.dmem.get? p) → HoleUnmapped d' →
        NoNonCanonical d' → EntryPre S Sw stackSize unit x R own buf cap { m with dmem := d' } retAddr := by
  obtain ⟨hin, hout, hstk, hmod, hdf, hret, ⟨rt, σ, tb, cell, off, hC, hpre, hown⟩, ha1, ha2, ha3, -⟩ := h
  refine ⟨σ, hown.symm, fun d' hd hu hnc => ?_⟩
  obtain ⟨hs, hinv, ⟨hl1, hl2, hl3⟩, hso, ⟨hg1, hg2, hg3⟩, hgo⟩ := hpre
  have dIn : ∀ p, R p → d'.get? p = m.dmem.get? p := fun p hp => hd p (.inl hp)
  have dOut : ∀ p, InRange (reg m .rsi) 32 p → d'.get? p = m.dmem.get? p := fun p hp => hd p (.inr (.inl hp))
  have dBuf : ∀ p, InRange buf (unit * cap) p → d'.get? p = m.dmem.get? p :=
    fun p hp => hd p (.inr (.inr (.inl hp)))
  have dStk : ∀ p, scratchRet m stackSize p → d'.get? p = m.dmem.get? p :=
    fun p hp => hd p (.inr (.inr (.inr (.inl hp))))
  have dRt : ∀ p, scratchRet m S p → d'.get? p = m.dmem.get? p :=
    fun p hp => hd p (.inr (.inr (.inr (.inr (.inl hp)))))
  have dOwn : ∀ p, σ.own p → d'.get? p = m.dmem.get? p :=
    fun p hp => hd p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
  have dLive : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → d'.get? p = m.dmem.get? p :=
    fun b hb p hp => hd p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, hb, hp⟩)))))))
  have dGot : ∀ l ∈ runtimeSyms, ∀ p, InRange (gotAddr l) 8 p → d'.get? p = m.dmem.get? p :=
    fun l hl p hp => hd p (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨l, hl, hp⟩)))))))
  have stk : ∀ n, (∀ p, scratchRet m n p → d'.get? p = m.dmem.get? p) → StackOk m n →
      StackOk { m with dmem := d' } n := fun n hn h => ⟨h.1, h.2.1, fun i hi => by
    show (d'.get? (rspOf m - BitVec.ofNat 64 n + BitVec.ofNat 64 i)).isSome
    rw [hn _ (ProverAsm.Runtime.inRange_add hi)]
    exact h.2.2 i hi⟩
  have hret' : BytesAt d' (rspOf m)
      (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)) := fun i hi => by
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    exact (dStk _ (ret_scratchRet hi8)).trans (hret i hi)
  have hlive : LiveApart σ d' := ⟨hl1, hl2, fun b hb => ⟨fun i hi => by
    rw [dLive b hb _ (ProverAsm.Runtime.inRange_add hi)]
    exact (hl3 b hb).1 i hi, (hl3 b hb).2⟩⟩
  have hgot : GotSlots σ d' := ⟨fun l hl => ⟨(hg1 l hl).1.of_agree fun _ hi =>
    dGot l hl _ (ProverAsm.Runtime.inRange_add hi), (hg1 l hl).2⟩, hg2, hg3⟩
  exact ⟨InputAt.congr hin dIn, outputAt_congr hout dOut dBuf, stk _ dStk hstk, hmod, hdf, hret',
    ⟨rt, σ, tb, cell, off, hC, ⟨stk _ dRt hs, rt.inv_frame _ _ _ hinv dOwn, hlive, hso, hgot, hgo⟩, hown⟩,
    ha1, ha2, ha3, hu, hnc⟩

/-- `EntryPre` leaves the hole unmapped. -/
theorem entryPre_hole (h : EntryPre S Sw stackSize unit x R own buf cap m retAddr) : HoleUnmapped m.dmem := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hu, -⟩ := h
  exact hu

/-- `EntryPre` maps no non-canonical byte. -/
theorem entryPre_canon (h : EntryPre S Sw stackSize unit x R own buf cap m retAddr) : NoNonCanonical m.dmem := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hc⟩ := h
  exact hc

/-- **`EntryPre` without one byte** that it does not constrain. -/
theorem entryPre_erase (h : EntryPre S Sw stackSize unit x R own buf cap m retAddr) :
    ∃ σ : RtState, σ.own = own ∧ ∀ q, ¬ EntryReads S stackSize unit R buf cap σ m q →
      EntryPre S Sw stackSize unit x R own buf cap { m with dmem := m.dmem.erase q } retAddr := by
  have hu := entryPre_hole h
  have hn := entryPre_canon h
  obtain ⟨σ, ho, hc⟩ := entryPre_congr h
  refine ⟨σ, ho, fun q hq => hc _ (fun p hp => get?_erase_ne fun e => hq (e ▸ hp)) (fun p hp => ?_)
    fun p h1 h2 => ?_⟩
  · by_cases e : p = q
    · rw [e, get?_erase_self]
      rfl
    · rw [get?_erase_ne e]
      exact hu p hp
  · by_cases e : p = q
    · rw [e, get?_erase_self]
      rfl
    · rw [get?_erase_ne e]
      exact hn p h1 h2

/-- **`EntryPre` with one byte changed** that it does not constrain, outside the hole and below `2 ^ 56`. -/
theorem entryPre_insert (h : EntryPre S Sw stackSize unit x R own buf cap m retAddr) :
    ∃ σ : RtState, σ.own = own ∧ ∀ q b, ¬ EntryReads S stackSize unit R buf cap σ m q → ¬ InHole q →
      q.toNat < 2 ^ 56 →
      EntryPre S Sw stackSize unit x R own buf cap { m with dmem := m.dmem.insert q b } retAddr := by
  have hu := entryPre_hole h
  have hn := entryPre_canon h
  obtain ⟨σ, ho, hc⟩ := entryPre_congr h
  refine ⟨σ, ho, fun q _ hq hh hlo => hc _ (fun p hp => get?_insert_ne fun e => hq (e ▸ hp)) (fun p hp => ?_)
    fun p h1 h2 => ?_⟩
  · have e : p ≠ q := fun e => hh (e ▸ hp)
    rw [get?_insert_ne e]
    exact hu p hp
  · have e : p ≠ q := fun e => by subst e; omega
    rw [get?_insert_ne e]
    exact hn p h1 h2

end

/-! ## Starts without the image -/

section
variable [Host]

/-- Byte `i` of `ZERO_STATE`, the zero Keccak state that the Merkle sink reads. -/
def zeroByte (i : Nat) : BitVec 64 := (Kraken.label! zeroStateTable.1).toBitVec + BitVec.ofNat 64 i

/-- Without a byte of `ZERO_STATE` the linked file's part is false. -/
theorem not_imageAt_erase {T : Nat} {d : DataMem} {i : Nat} (hi : i < 200) : ¬ ImageAt T (d.erase (zeroByte i)) :=
    fun h => by
  have hl : i < zeroStateTable.2.length := by
    show i < (List.replicate 200 (0 : UInt8)).length
    rw [List.length_replicate]
    exact hi
  have hz : zeroStateTable ∈ absorbTables := List.mem_cons_self
  have h1 : (d.erase (zeroByte i)).get? (zeroByte i) = some (zeroStateTable.2[i]'hl) :=
    (h.tab zeroStateTable hz (by decide +kernel)).1.1 i hl
  rw [get?_erase_self] at h1
  cases h1

/-- With the offset word of `SCRATCH`'s `tls_index` not `0` the linked file's part is false. -/
theorem not_imageAt_index {T : Nat} {d : DataMem} :
    ¬ ImageAt T (d.insert (addrOf scratchTlsIndexLabel + 8#64) 1) := fun h => by
  have h0 := h.index.2.2.2
  have h1 : wordOf (d.insert (addrOf scratchTlsIndexLabel + 8#64) 1) (addrOf scratchTlsIndexLabel + 8#64) 8 /
      256 ^ 0 % 256 = (((d.insert (addrOf scratchTlsIndexLabel + 8#64) 1).get?
        (addrOf scratchTlsIndexLabel + 8#64 + BitVec.ofNat 64 0)).getD 0).toNat :=
    digit_sum (fun j => (((d.insert (addrOf scratchTlsIndexLabel + 8#64) 1).get?
      (addrOf scratchTlsIndexLabel + 8#64 + BitVec.ofNat 64 j)).getD 0).toNat) (fun _ => UInt8.toNat_lt _) 8 0
      (by decide)
  rw [h0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, get?_insert_self] at h1
  exact absurd h1 (by decide)

end

section
variable [Host] {placed : ∀ [Host], Prop} {S Sw stackSize unit : Nat} {x : Input} {R own : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m : MachineData} {retAddr : Int64}

/-- **A start without `ZERO_STATE`**: from a start of the end statements where a byte of it is none that `EntryPre`
constrains, a start of the end statements where `ImageAt` is false. -/
theorem table_open (hp : placed) (h : EntryPre S Sw stackSize unit x R own buf cap m retAddr) :
    ∃ σ : RtState, σ.own = own ∧ ∀ i < 200, ¬ EntryReads S stackSize unit R buf cap σ m (zeroByte i) →
      ∃ m' : MachineData, placed ∧ EntryPre S Sw stackSize unit x R own buf cap m' retAddr ∧
        ∀ T, ¬ ImageAt T m'.dmem := by
  obtain ⟨σ, ho, hc⟩ := entryPre_erase h
  exact ⟨σ, ho, fun _ hi hq => ⟨_, hp, hc _ hq, fun _ => not_imageAt_erase hi⟩⟩

/-- **A start with another `tls_index` of `SCRATCH`**: the same, the first byte of its offset word `1`. -/
theorem index_open (hp : placed) (h : EntryPre S Sw stackSize unit x R own buf cap m retAddr) :
    ∃ σ : RtState, σ.own = own ∧
      (¬ EntryReads S stackSize unit R buf cap σ m (addrOf scratchTlsIndexLabel + 8#64) →
        ¬ InHole (addrOf scratchTlsIndexLabel + 8#64) → (addrOf scratchTlsIndexLabel + 8#64).toNat < 2 ^ 56 →
          ∃ m' : MachineData, placed ∧ EntryPre S Sw stackSize unit x R own buf cap m' retAddr ∧
            ∀ T, ¬ ImageAt T m'.dmem) := by
  obtain ⟨σ, ho, hc⟩ := entryPre_insert h
  exact ⟨σ, ho, fun hq hh hlo => ⟨_, hp, hc _ 1 hq hh hlo, fun _ => not_imageAt_index⟩⟩

/-- **If the end statements' premises gave the linked file's part**, each byte of `ZERO_STATE` would be in the input,
the output, the stack, the runtime's memory, a live heap block or a GOT slot of the runtime, in each start. -/
theorem reads_of_supply (hsup : ∀ m' : MachineData, placed →
      EntryPre S Sw stackSize unit x R own buf cap m' retAddr → ∃ T, ImageAt T m'.dmem) (hp : placed)
    (h : EntryPre S Sw stackSize unit x R own buf cap m retAddr) :
    ∃ σ : RtState, σ.own = own ∧ ∀ i < 200, EntryReads S stackSize unit R buf cap σ m (zeroByte i) := by
  obtain ⟨σ, ho, hc⟩ := table_open hp h
  refine ⟨σ, ho, fun i hi => Classical.byContradiction fun hq => ?_⟩
  obtain ⟨m', hp', h', hn⟩ := hc i hi hq
  obtain ⟨T, hT⟩ := hsup m' hp' h'
  exact hn T hT

end

end

#guard_axioms entryPre_congr
#guard_axioms entryPre_erase
#guard_axioms entryPre_insert
#guard_axioms table_open
#guard_axioms index_open
#guard_axioms reads_of_supply

end ProverX64V3Clmul.Shim.EntryImage
