module

public import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# The thread-local offsets of an executable

In an executable for x86-64 (variant II of thread-local storage) the thread's block of the program's `PT_TLS` segment
ends at the thread pointer, its size rounded up to its alignment. The linker writes at each operand `S@DTPOFF + a` of
the pinned code the displacement from the thread pointer, `st_value - rounded size + a` (`tpoff`).

- `UseOk`: the displacement of one operand is that number. A program that reads the file decides it for each operand.
- `StaticBlock`: the thread's block is where variant II puts it. A fact of the loader and the C library.
- `access_eq`: from both, `RAX = thread pointer` plus the displacement is the block's address plus `st_value + a`.
- `model_access_eq`: the same address is the model's, where the contract's block `tb` is the thread pointer and the
  label `S@DTPOFF` has the value `tpoff`.
-/

namespace ProverAsm.Runtime.TlsPair

open NativeRustcX64

@[expose] public section

/-- `n` rounded up to a multiple of `al` (`al ≤ 1`: `n`). -/
def alignUp (n al : Nat) : Nat := if al ≤ 1 then n else (n + al - 1) / al * al

/-- The offset from the thread pointer of the thread-local of value `v` in a segment of `memsz` bytes aligned to `al`. -/
def tpoff (v memsz al : Nat) : Int := (v : Int) - (alignUp memsz al : Int)

/-- The displacement `disp` in the file is the one of `S@DTPOFF + a`, `v` the value of `S`. -/
def UseOk (memsz al v : Nat) (a disp : Int) : Prop := disp = tpoff v memsz al + a

instance (memsz al v : Nat) (a disp : Int) : Decidable (UseOk memsz al v a disp) := inferInstanceAs (Decidable (_ = _))

/-- **Variant II**: the thread's block `blk` of the segment of `memsz` bytes aligned to `al` ends, rounded up, at the
thread pointer `tp`. -/
def StaticBlock (tp blk : BitVec 64) (memsz al : Nat) : Prop := blk = tp - BitVec.ofNat 64 (alignUp memsz al)

end

public section

private theorem ofInt_tpoff (v memsz al : Nat) :
    BitVec.ofInt 64 (tpoff v memsz al) = BitVec.ofNat 64 v - BitVec.ofNat 64 (alignUp memsz al) := by
  have h : BitVec.ofInt 64 (tpoff v memsz al) + BitVec.ofNat 64 (alignUp memsz al) = BitVec.ofNat 64 v := by
    rw [← BitVec.ofInt_natCast 64 (alignUp memsz al), ← BitVec.ofInt_add, tpoff, Int.sub_add_cancel, BitVec.ofInt_natCast]
  rw [← h, BitVec.add_sub_cancel]

/-- **The machine's access is at the thread-local's address**: the thread pointer plus the file's displacement is the
block's address plus the symbol's value plus the addend. -/
theorem access_eq {tp blk : BitVec 64} {memsz al v : Nat} {a disp : Int} (hblk : StaticBlock tp blk memsz al)
    (h : UseOk memsz al v a disp) :
    tp + BitVec.ofInt 64 disp = blk + BitVec.ofNat 64 v + BitVec.ofInt 64 a := by
  rw [hblk, h, BitVec.ofInt_add, ofInt_tpoff]
  generalize BitVec.ofNat 64 v = x
  generalize BitVec.ofNat 64 (alignUp memsz al) = y
  generalize BitVec.ofInt 64 a = z
  bv_omega

/-- **The model's access is at the same address**, where its block `tb` is the thread pointer and the label `d`
(`S@DTPOFF`) has the value `tpoff`. -/
theorem model_access_eq [Kraken.Labels] {tp blk : BitVec 64} {memsz al v : Nat} {a disp : Int} {d : _root_.Label}
    (hblk : StaticBlock tp blk memsz al) (h : UseOk memsz al v a disp)
    (hd : (Kraken.label! d).toBitVec = BitVec.ofInt 64 (tpoff v memsz al)) :
    tp + ((Kraken.label! d).toBitVec + BitVec.ofInt 64 a) = tp + BitVec.ofInt 64 disp ∧
      tp + ((Kraken.label! d).toBitVec + BitVec.ofInt 64 a) = blk + BitVec.ofNat 64 v + BitVec.ofInt 64 a := by
  have e : tp + ((Kraken.label! d).toBitVec + BitVec.ofInt 64 a) = tp + BitVec.ofInt 64 disp := by
    rw [hd, h, BitVec.ofInt_add]
  exact ⟨e, e.trans (access_eq hblk h)⟩

end

end ProverAsm.Runtime.TlsPair
