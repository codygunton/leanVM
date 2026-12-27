module

public import ProverAsm.Commit.X64.Keep.SegOnce
public import ProverAsm.Commit.X64.Absorb.AX

/-!
# A sink call at its claim's `xchgb`

- `xchg_flag`: at `absorb`'s cut `cX` the flags are allocated, and the machine is at an atomic access (`AtomicAt`) to
one byte: the builder's flags' pointer, in the machine's memory there, plus the block's index, below the flags' count.
- `blockLog_of`: the block's index is that of the model.

The `xchgb` is not run here.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}

/-- **The byte of the claim's `xchgb`**: at `cX` in a call of `absorb` entered at `m1`, the builder at `p` (its RDI),
the flags are allocated, the block's index is below their count, and the machine is at an atomic access to the flag of
that index, at the flags' pointer that the machine's memory holds. -/
theorem xchg_flag {ka : Nat} (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    {m1 : MachineData} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cX
      (Absorb.PX rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own)) :
    let p := reg m1 .rdi
    let t := first / 2 ^ (g 25).toNat
    OnceDone p s.data.dmem ∧ t < flagsLen p s.data.dmem ∧
      AtomicAt Host.exe [(flagsPtr p s.data.dmem + BitVec.ofNat 64 t, 1)] s := by
  intro p t
  obtain ⟨⟨-, -, -, hon, -⟩, hidx, hlt, hu288, hu296, -⟩ := hA.p
  obtain ⟨σ, ⟨f, nf⟩, -, -, ⟨hw, -, -, -⟩, -, -, -, -⟩ := hon
  replace hidx : (g 27).toNat = t := hidx.trans (Nat.shiftRight_eq_div_pow _ _)
  have hptr : flagsPtr p s.data.dmem = g 26 := by
    show BitVec.ofNat 64 (wordOf s.data.dmem (off p 288) 8) = _
    rw [wordOf_of_usizeAt hu288, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen : flagsLen p s.data.dmem = (g 24).toNat := wordOf_of_usizeAt hu296
  have hbase : g 29 = g 26 + BitVec.ofNat 64 (g 27).toNat := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 26) (.var 27)) 3 0 rfl
    rw [Env.base_eq (show (Absorb.cX.envAt ka g s.data).regions[3]? = some (g 29, 1) from rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal]
    show BinOp.apply .add .W64 (g 26) (g 27) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, by rw [hlen, ← hidx]; exact hlt, ?_⟩
  · have hw := hw.2
    unfold off at hw
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
    exact hw
  · obtain ⟨k', sz, e, r, h1, h2, h3, h4⟩ := xchg_atomic hpa hA
    refine ⟨k', _, sz, h1, h2, h3, _, List.mem_singleton_self _, rfl, h4.trans ?_⟩
    rw [hbase, hptr, hidx]

omit [Host] in
/-- The block's log in `absorb`: a block of `2 ^ b` rows of the builder's row bytes. -/
theorem blockLog_of {g : Nat → BitVec 64} {b : Nat} (hs : Absorb.Shape st xs g) (hb : Absorb.Block st first g)
    (h0 : 0 < st.leaves.rowBytes) (hlen : 8 * xs.length = 2 ^ b * st.leaves.rowBytes) : (g 25).toNat = b := by
  refine Nat.pow_right_injective (Nat.le_refl 2) ?_
  show 2 ^ (g 25).toNat = 2 ^ b
  rw [← hb.1, hs.2.2.1, hlen, Nat.mul_div_cancel _ h0]

end

end

#guard_axioms xchg_flag

end ProverAsm.Commit.X64.Keep
