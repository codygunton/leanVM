module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Table
public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Walks
public import ProverAsm.Bus.X64.Sort.QsK.SsLoc
public import ProverAsm.Bus.X64.Sort.SmallP.Entry

/-!
# `quicksort<Range<usize>>`'s small sort: into the frame's top

From the cuts `top388`, `top285`, `topRp` that `to_top` gives, the edges that run no code and place the born
regions: `to_s2` (`v[0]`, `v[h]`, the scratch's `[0]` and `[h]`), `to_s8` (`v[0, 4)`), `to_rp` (the spill). With
them the addresses the cuts' aliases name (`rspR_eq`, `ev_hS`), the parts of the slice and the stack (`vL`, `spL`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Addresses -/

/-- RSP, from the frame's top: `32` below the scratch. -/
theorem rspR_eq (m0 : MachineData) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-808) + BitVec.ofNat 64 32 = sp m0 := by
  rw [← sp_eq, BitVec.add_assoc]
  congr 1

/-- The spill, from the frame's top: `24` below the scratch. -/
theorem spill_eq (m0 : MachineData) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-800) = sp m0 - BitVec.ofNat 64 24 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  congr 1

section
variable [Kraken.Labels] {E : Env} {n : Nat}

/-- `h = n / 2`. -/
theorem ev_hS (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : hS.eval E = BitVec.ofNat 64 (n / 2) := by
  show (Sym.bin .shr .W64 (.var 21) (.lit 1)).eval E = _
  rw [ev_shr1, ev_var, h21]
  apply BitVec.eq_of_toNat_eq
  rw [Coarsen.floor_half, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

/-- `16 x`. -/
theorem ev_sh4 {x : Sym} {h : Nat} (hx : x.eval E = BitVec.ofNat 64 h) (hh : h < 2 ^ 60) :
    (sh4 x).eval E = BitVec.ofNat 64 (16 * h) :=
  ev_shl4 hx hh

/-- `alignFact r 16`: region `r`'s base 16-aligned. -/
theorem alignR {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    (hal : b.toNat % 16 = 0) : ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  show (BinOp.apply .and .W64 ((Sym.ptr r 0).eval env) (BitVec.ofNat 64 15)).toNat < 1
  rw [show (Sym.ptr r 0).eval env = b + BitVec.ofInt 64 0 by show env.base r + _ = _; rw [Env.base_eq hb]]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- `cur`'s element `j`, a part of the slice. -/
abbrev vL (pre : List T) (j : Nat) : Loc := .sl (16 * (pre.length + j))

/-- The scratch's byte `o`, a part of the stack below the frame. -/
abbrev spL (S o : Nat) : Loc := .stk (S - 824 + o)

omit [Host] in
theorem vL_addr (pre : List T) (j : Nat) : (vL pre j).addr m0 S = el (vC m0 pre) j := by
  show reg m0 .rdi + _ = reg m0 .rdi + BitVec.ofNat 64 (16 * pre.length) + _
  rw [addr_add, Nat.mul_add]

theorem spL_addr (hpre : Pre LeR rt S L σ xs m0) (hS : rng.F ≤ S) {o : Nat} (ho : o ≤ 824) :
    (spL S o).addr m0 S = sp m0 + BitVec.ofNat 64 o := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hF : rng.F = 864 := rfl
  apply BitVec.eq_of_toNat_eq
  show (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 824 + o)).toNat = _
  rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), toNat_add_ofNat _ _ (by rw [sp_toNat (by omega)]; omega),
    sp_toNat (by omega), rsp_sub hS0]
  omega

theorem spL_el (hpre : Pre LeR rt S L σ xs m0) (hS : rng.F ≤ S) {j : Nat} (hj : 16 * j ≤ 824) :
    (spL S (16 * j)).addr m0 S = el (sp m0) j :=
  spL_addr hpre hS hj

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
