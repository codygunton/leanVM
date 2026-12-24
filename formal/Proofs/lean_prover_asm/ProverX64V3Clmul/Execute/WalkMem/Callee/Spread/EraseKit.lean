module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseLeaves
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Env
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseRep
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `Mem::spread` (x86-64): what the erase leaves

`Erased F ma ctrl t I d vh st`: after the bucket `I` holding the popped cell is taken out of the
links' table (`erase_run`), memory is `d` but for the frame's slots of the moved `Vec` (its capacity
at `8`, pointer at `24`, length and pointer at `64`), the header's `growth_left` and `items` (at the
`Mem`'s `712`, `720`) and the control bytes, which are the erased table's (`eraseT`).

The lemmas the erase's walks share: `Off.sub` (a part of a further region), `inRange_add`
(a write's bytes as a range), `body_leaf` (a leaf's RSP, R12, R15).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (WordAt)
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt)

@[expose] public section

/-- The frame's bytes the erase writes: the moved `Vec`'s capacity (`8`), its pointer (`24`), its
length and pointer again (`64`). -/
def eraseSlot (i : Nat) : Prop := (8 ≤ i ∧ i < 16) ∨ (24 ≤ i ∧ i < 32) ∨ (64 ≤ i ∧ i < 80)

/-- What the body keeps: RSP, R12, R15, RBP and the direction flag. -/
def BodyKept (st0 st : MachineData) : Prop :=
  rspOf st = rspOf st0 ∧ reg st .r12 = reg st0 .r12 ∧ reg st .r15 = reg st0 .r15 ∧
    reg st .rbp = reg st0 .rbp ∧ st.df = st0.df

/-- **The links' bucket `I` taken out, at `st`, from `d`**: memory mapped as `d`'s; the frame's
bytes but the slots kept, and every byte off the frame, the `Mem`'s `712..728` and the control
bytes; the control bytes the erased table's; `growth_left` one up when the bucket is `EMPTY`,
`items` one down; the moved `Vec` `vh`'s capacity and pointer at the frame's `8` and `24`. -/
structure Erased (F ma ctrl : BitVec 64) (t : LinkT) (I : Nat) (d : DataMem) (vh : VecHdr)
    (st : MachineData) : Prop where
  kept : Kept d st.dmem
  frame : ∀ i < frameBytes, ¬ eraseSlot i →
    st.dmem.get? (F + BitVec.ofNat 64 i) = d.get? (F + BitVec.ofNat 64 i)
  other : ∀ p, ¬ InRange F frameBytes p → ¬ InRange (ma + 712#64) 16 p →
    ¬ InRange ctrl (t.mask + 17) p → st.dmem.get? p = d.get? p
  ctrlB : ∀ j < t.mask + 16, st.dmem.get? (ctrl + BitVec.ofNat 64 j) = some ((eraseT t I).ctrl j)
  growth : ∀ w, w + 1 < 2 ^ 64 → WordAt d (ma + 712#64) 8 w →
    WordAt st.dmem (ma + 712#64) 8 (if eraseDel t I then w else w + 1)
  items : ∀ n, 0 < n → WordAt d (ma + 720#64) 8 n → WordAt st.dmem (ma + 720#64) 8 (n - 1)
  cap : WordAt st.dmem (F + 8#64) 8 vh.cap.toNat
  ptr : WordAt st.dmem (F + 24#64) 8 vh.ptr.toNat

end

public section

theorem BodyKept.refl (st : MachineData) : BodyKept st st := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem BodyKept.trans {a b c : MachineData} (h1 : BodyKept a b) (h2 : BodyKept b c) :
    BodyKept a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- **A part of a further region** is one. -/
theorem Off.sub {F ma b : BitVec 64} {n o k : Nat} {d : DataMem} (h : Off F ma d b n)
    (hk : o + k ≤ n) (hk0 : 0 < k) : Off F ma d (b + BitVec.ofNat 64 o) k := by
  obtain ⟨hm, hnw, hF, hM⟩ := h
  unfold NoWrap at hnw
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm (o + i) (by omega)
  · unfold NoWrap; omega
  · unfold Apart at *; omega
  · unfold Apart at *; omega

/-- **A write's bytes**: the `n` bytes `o` from `b` (not wrapping), as a range. -/
theorem inRange_add {b p : BitVec 64} {o n : Nat}
    (h1 : b.toNat + o ≤ p.toNat) (h2 : p.toNat < b.toNat + o + n) :
    InRange (b + BitVec.ofNat 64 o) n p := by
  unfold InRange
  rw [BitVec.toNat_sub, KeccakGkr.toNat_add_of_lt (by omega)]
  omega

/-- A one-byte write's byte. -/
theorem eq_of_toNat_add {b p : BitVec 64} {o : Nat} (hnw : b.toNat + o < 2 ^ 64)
    (h : p.toNat = b.toNat + o) : p = b + BitVec.ofNat 64 o :=
  BitVec.eq_of_toNat_eq (by rw [KeccakGkr.toNat_add_of_lt hnw]; exact h)

/-- The byte a one-byte write of `trunc W8 x` stores. -/
theorem byteOf_trunc8 (x : BitVec 64) :
    byteOf (UnOp.apply .trunc .W8 x) 0 = UInt8.ofNat (x.toNat % 256) := by
  simp only [byteOf, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, Nat.mul_zero,
    Nat.pow_zero, Nat.div_one]
  congr 1
  omega

variable [Kraken.Labels]

/-- **A body leaf** (`bodyOk`): RSP at the frame's `8`, R12 the `Mem`, R15 `v`. -/
theorem body_leaf {F ma vp : BitVec 64} {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hm : Match (senv F ma vp st rs ro vars ret) S st') (hb : bodyOk S = true) :
    rspOf st' = F + 8#64 ∧ reg st' .r12 = ma ∧ reg st' .r15 = vp := by
  simp only [bodyOk, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨hrsp, hr12⟩, hr15⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · show st'.regs.get64 .rsp = _
    rw [leaf_ptr hm hrsp, senv_base0]; rfl
  · show st'.regs.get64 .r12 = _
    rw [leaf_ptr hm hr12, senv_base1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show st'.regs.get64 .r15 = _
    rw [leaf_ptr hm hr15, senv_base2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- A leaf's register its state keeps as the atom. -/
theorem leaf_keep {env : Env} {S : SState} {st' : MachineData} (hm : Match env S st')
    {rs : List Reg64} (h : keepsAll S rs = true) {r : Reg64} (hr : r ∈ rs) :
    reg st' r = env.regs r :=
  reg_of_keepsAll (fun r v h ↦ hm.regs r v h) h hr

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
