module

public import ProverAsm.Bus.X64.VFold.Rows
public meta import ProverAsm.Bus.X64.VFold.Rows

/-!
# `vertical::fold`'s task: the first input group's rows: what its walks start from

The definitions and facts of `Rw2` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (limbW)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- At the full rows' path `rf2`: `Ph`, `2 g` (ghost 47) not covered, its sixty-four rows within
the table, region 15 (ghost 44) their 1536 bytes. -/
structure Prf2 [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d, Runs inputs i m0 g where
  g47 : g 47 = BitVec.ofNat 64 (2 * (g 31).toNat)
  nc : Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat)) (16 * (2 * (g 31).toNat) + 16) = false
  rows : ∃ v, (vIn inputs (task inputs i).1).data = .rows v ∧ 128 * (g 31).toNat + 64 ≤ v.size ∧
    g 44 = dbuf m0 (task inputs i).1 + BitVec.ofNat 64 (3072 * (g 31).toNat)

/-- Sixty-four rows from `n0` at the local area's 4096, the identity past the table. -/
def PadAt (d : DataMem) (l : BitVec 64) (v : Array E) (n0 : Nat) : Prop :=
  ∀ e < 64, ∀ c (hc : c < 3), ∀ t < 8, d.get? (l + BitVec.ofNat 64 (4096 + (24 * e + 8 * c + t))) =
    some (Sym.byteOf (limbW (v.getD (n0 + e) 1) ⟨c, hc⟩) t)

/-- After the padded rows' copy `pd2`: `Ph`, `2 g` (ghost 47) not covered, its rows past the table's
end, padded with the identity at 4096. -/
structure Ppd2 [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d, Runs inputs i m0 g where
  g47 : g 47 = BitVec.ofNat 64 (2 * (g 31).toNat)
  nc : Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat)) (16 * (2 * (g 31).toNat) + 16) = false
  rows : ∃ v, (vIn inputs (task inputs i).1).data = .rows v ∧ v.size < 128 * (g 31).toNat + 64 ∧
    PadAt d.dmem (g 23) v (128 * (g 31).toNat)

/-- Input group `n` of rows, not covered: its rows from `m = 64 n` transposed. -/
theorem get_rows {x : Vertical.Input} {v : Array E} (hd : x.data = .rows v) {n m : Nat} (hm : 64 * n = m)
    (hnc : Vertical.covered x.ones (16 * n) (16 * n + 16) = false) :
    x.get n = Vertical.loadRuns fun e => v.getD (m + e) 1 := by
  unfold Vertical.Input.get
  rw [hnc, hd]
  simp only [Bool.false_eq_true, ↓reduceIte, Vertical.load, hm]

theorem getD_of_lt {v : Array E} {e : Nat} (h : e < v.size) : v.getD e 1 = v.toList[e]'(by simpa using h) := by
  simp [Array.getD, h]

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **A row's limb's byte** wherever `Mem` holds: byte `t` of limb `c` of row `e`, at
`24 e + 8 c + t` of the input's data. -/
theorem row_byte (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {d : MachineData}
    (hM : Mem S inputs dst i m0 d) {t : Nat} (ht : t < 3) {v : Array E} (hd : (vIn inputs t).data = .rows v)
    {e c u : Nat} (he : e < v.size) (hc : c < 3) (hu : u < 8) :
    d.dmem.get? (dbuf m0 t + BitVec.ofNat 64 (24 * e + (8 * c + u))) =
      some (Sym.byteOf (limbW (v.getD e 1) ⟨c, hc⟩) u) := by
  obtain ⟨⟨-, hdat, -⟩, -, -⟩ := input_at hpre ht
  rw [hd] at hdat
  obtain ⟨-, p, hp8, -, hes, hwin⟩ := hdat
  have hdb : dbuf m0 t = p := by rw [dbuf, word_of_usizeAt hp8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl : (v.toList.flatMap E.toBytes).length = 24 * v.size := by
    rw [ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length,
      Array.length_toList]
  rw [hdb, byte_now hpre hS hM (hwin _ (by omega)), ProverAsm.Bus.X64.ProductsInto.BytesAt.get? hes.2 (by rw [hl]; omega),
    ProverAsm.Bus.X64.ProductsInto.inBytes_getElem? v.toList (by simpa using he) hc hu, getD_of_lt he]

omit [Host] in
theorem rf2_cv : (rf2.dirty ++ dirtyB ++ [(8, 5632, 5632 + 1536)]).all
    (covered [] (exOf [] (resS 5632 400)) rf2 g2) = true := by
  heavy_decide

omit [Host] in
theorem pd2_cv : (pd2.dirty ++ dirtyB ++ [(8, 5632, 5632 + 1536)]).all
    (covered [] (exOf [] (resS 5632 400)) pd2 g2) = true := by
  heavy_decide

end

end

end ProverAsm.Bus.X64.VFold
