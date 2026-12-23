module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Facts
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Walks
public import ProverAsm.Bus.X64.Sort.Qs.Tails
public import ProverAsm.Bus.X64.Sort.QsK.SsTop

/-!
# `quicksort<(usize, usize)>`'s small sort: the addresses its cuts name

RSP from the frame's top (`rsp_eq`) and `16 x` (`ev_sh4`). `ss` unpacked is `Ss.pss_elim`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

/-! ## Addresses -/

/-- RSP, from the frame's top: `16` below the scratch. -/
theorem rsp_eq (m0 : MachineData) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-792) + BitVec.ofNat 64 16 = sp m0 := by
  rw [← sp_eq, BitVec.add_assoc]
  congr 1

section
variable [Kraken.Labels] {E : Env}

/-- `16 x`. -/
theorem ev_sh4 {x : Sym} {h : Nat} (hx : x.eval E = BitVec.ofNat 64 h) (hh : h < 2 ^ 60) :
    (sh4 x).eval E = BitVec.ofNat 64 (16 * h) :=
  ev_shl4 hx hh

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
