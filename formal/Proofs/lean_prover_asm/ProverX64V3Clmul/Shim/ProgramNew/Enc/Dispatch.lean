module

public import ProverX64V3Clmul.Shim.ProgramNew.Jump

/-!
# The dispatch through `.LJTI188_0`

`arm_dispatch`: at any cut of `Program::new` that places `.LJTI188_0` (region `9`) and `TABLES`
(region `8`), the jump `jmpq *%rax` after `leaq .LJTI188_0(%rip), %rdx; movslq (%rdx,%rax,4), %rax;
addq %rdx, %rax`, its index `x` an instruction's tag `t < 6`, goes to arm `t` (`armAt`), the
table's entry read by `jt_entry` (`Jump.lean`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}
  {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- A label region's base ghost is its label's address. -/
theorem base_label (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {r q n : Nat}
    {l : Label} (hr : c.rs[r]? = some (q, n)) (hl : c.labels.lookup l = some r) :
    g q = (Kraken.label! l).toBitVec := by
  have hb : (c.envAt k g st.data).regions[r]? = some (g q, n) := by
    show (c.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  rw [← Env.base_eq hb]
  exact hA.m.labels l r hl

/-- The arms' labels are at their directives. -/
theorem armAt_label (hp : Placed code k) {t : Nat} (ht : t < 6) :
    Kraken.label! ((jumpTables[0]).2[t]'(by show t < 6; omega)) = Host.addrOf (k + armAt.getD t 0) := by
  match t, ht with
  | 0, _ => exact hp.label label_19_at
  | 1, _ => exact hp.label label_27_at
  | 2, _ => exact hp.label label_34_at
  | 3, _ => exact hp.label label_39_at
  | 4, _ => exact hp.label label_46_at
  | 5, _ => exact hp.label label_53_at

/-- **The dispatch through `.LJTI188_0`**: at a cut that places `TABLES` (region `8`) and
`.LJTI188_0` (region `9`), the jump through the table at the index `x`, a tag `t < 6`, goes to arm
`t` (`jt_entry`). -/
theorem arm_dispatch {r : Run} (hr : r.Ok rt S) (hS : fsz ≤ S) (hA : r.At S c P g st)
    (hc : DirtyOk c = true) (h8 : c.rs[8]? = some (23, 56))
    (hl8 : c.labels.lookup gPowTablesLabel = some 8) (hl9 : c.labels.lookup ".LJTI188_0" = some 9)
    {x : Sym} {t : Nat} (ht : t < 6) (hx : (x.eval (c.envAt r.k g st.data)).toNat = t) :
    Int64.ofBitVec ((Sym.bin .add .W64 (.label ".LJTI188_0") (.un (.sext .W32) .W64
      (.loadx 9 0 (.bin .mul .W64 x (.lit 4)) 4))).eval (c.envAt r.k g st.data)) =
      Host.addrOf (r.k + armAt.getD t 0) := by
  have h23 := base_label hA h8 hl8
  obtain ⟨v, hword, hv⟩ := jt_entry hr hS hA hc (h23.trans rfl) (t := jumpTables[0])
    (List.getElem_mem (by decide)) (j := t) (by show t < 6; omega)
  have hb9 : (c.envAt r.k g st.data).base 9 = addrOf ".LJTI188_0" := hA.m.labels _ 9 hl9
  have hidx : ((Sym.bin .mul .W64 x (.lit 4)).eval (c.envAt r.k g st.data)).toNat = 4 * t := by
    show (BinOp.apply .mul .W64 (x.eval _) (BitVec.ofNat 64 4)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, hx]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hload : (Sym.loadx 9 0 (.bin .mul .W64 x (.lit 4)) 4).eval (c.envAt r.k g st.data) =
      BitVec.ofNat 64 v.toNat := by
    show (c.envAt r.k g st.data).load 9 (0 + _) 4 = _
    rw [hidx, load32, hb9, Nat.zero_add]
    exact congrArg _ hword
  show Int64.ofBitVec (BinOp.apply .add .W64 (Kraken.Labels.label! ".LJTI188_0").toBitVec
    (UnOp.apply (.sext .W32) .W64 _)) = _
  rw [hload]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  have hsx : ((BitVec.ofNat 64 v.toNat).setWidth 32).signExtend 64 = v.signExtend 64 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [BitVec.setWidth_eq, hsx]
  show Int64.ofBitVec ((Kraken.label! jumpTables[0].1).toBitVec + v.signExtend 64) = _
  rw [hv, armAt_label hr.1 ht]
  rfl

end

end

end ProverX64V3Clmul.Shim.ProgramNew
