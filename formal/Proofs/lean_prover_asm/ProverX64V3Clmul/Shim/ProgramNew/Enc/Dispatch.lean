module

public import ProverX64V3Clmul.Shim.ProgramNew.Kit
public import ProverAsm.Runtime.LibcWitness.Bcmp

/-!
# The dispatch through `.LJTI188_0`

`arm_dispatch`: at any cut of `Program::new` that places `.LJTI188_0` (region `9`) and `TABLES`
(region `8`), the jump `jmpq *%rax` after `leaq .LJTI188_0(%rip), %rdx; movslq (%rdx,%rax,4), %rax;
addq %rdx, %rax`, its index `x` an instruction's tag `t < 6`, goes to arm `t` (`armAt`). The
table's word is the entry's (`jt0_kept`: its bytes are the function's to read, `JumpTablesOk`), the
entry's word the offset of the arm from the table.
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

/-- A 4-byte load is the word `wordOf` reads. -/
theorem env_load4 [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 4 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 4) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [ProverAsm.Model.End.Repr.addr_add]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}
  {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- A label region's base ghost is its label's address. -/
theorem base_label (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st) {r q n : Nat}
    {l : Label} (hr : c.rs[r]? = some (q, n)) (hl : c.labels.lookup l = some r) :
    g q = (Kraken.label! l).toBitVec := by
  have hb : (c.envAt k g st.data).regions[r]? = some (g q, n) := by
    show (c.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  rw [← Env.base_eq hb]
  exact hA.m.labels l r hl

/-- `.LJTI188_0`'s facts in `ProgramNewPre` (`JumpTablesOk`), its table at its label. -/
theorem jt0_facts (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    OffStack m0 S (addrOf ".LJTI188_0") 24 ∧ Mapped m0.dmem (addrOf ".LJTI188_0") 24 ∧
      RegionsApart [(addrOf ".LJTI188_0", 24)]
        (tablesRegion :: ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl)) ∧
      (∀ i < 24, ¬σ0.own (addrOf ".LJTI188_0" + BitVec.ofNat 64 i)) ∧
      ∀ t (h : t < 6), ∃ v : BitVec 32,
        BytesAt m0.dmem (addrOf ".LJTI188_0" + BitVec.ofNat 64 (4 * t))
          ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
        addrOf ".LJTI188_0" + v.signExtend 64 =
          (Kraken.label! ((jumpTables[0]).2[t]'(by show t < 6; omega))).toBitVec :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (jumpTables[0]) (List.getElem_mem (by decide))

/-- **`.LJTI188_0`'s bytes are as at the entry** at a cut whose dirty ranges are the frame's,
`TABLES`' or born regions'. -/
theorem jt0_kept (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : DirtyOk c = true)
    (h23 : g 23 = addrOf gPowTablesLabel) {i : Nat} (hi : i < 24) :
    st.data.dmem.get? (addrOf ".LJTI188_0" + BitVec.ofNat 64 i) =
      m0.dmem.get? (addrOf ".LJTI188_0" + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨hnw, hap⟩, hmap, hra, hown, -⟩ := jt0_facts hpre
  have hin : InRange (addrOf ".LJTI188_0") 24 (addrOf ".LJTI188_0" + BitVec.ofNat 64 i) := by
    unfold NoWrap at hnw
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  refine mine_kept hpre hS hA hc ⟨hmap i (by omega), hown i (by omega), fun hs => ?_⟩ ?_
  · unfold scratchRet at hs
    unfold Apart at hap
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by omega)] at hs
    rw [toNat_sub_ofNat hS0] at hap
    omega
  · rw [h23]
    exact fun h => hra _ ⟨_, List.mem_singleton_self _, hin⟩ ⟨_, List.mem_cons_self .., h⟩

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
`t`. -/
theorem arm_dispatch (hp : Placed code k) (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0)
    (hS : fsz ≤ S) (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : DirtyOk c = true)
    (h8 : c.rs[8]? = some (23, 56)) (hl8 : c.labels.lookup gPowTablesLabel = some 8)
    (hl9 : c.labels.lookup ".LJTI188_0" = some 9)
    {x : Sym} {t : Nat} (ht : t < 6) (hx : (x.eval (c.envAt k g st.data)).toNat = t) :
    Int64.ofBitVec ((Sym.bin .add .W64 (.label ".LJTI188_0") (.un (.sext .W32) .W64
      (.loadx 9 0 (.bin .mul .W64 x (.lit 4)) 4))).eval (c.envAt k g st.data)) =
      Host.addrOf (k + armAt.getD t 0) := by
  obtain ⟨-, -, -, -, hjt⟩ := jt0_facts hpre
  obtain ⟨v, hbytes, hv⟩ := hjt t ht
  have h23 := base_label hA h8 hl8
  have hb9 : (c.envAt k g st.data).base 9 = addrOf ".LJTI188_0" := hA.m.labels _ 9 hl9
  have hidx : ((Sym.bin .mul .W64 x (.lit 4)).eval (c.envAt k g st.data)).toNat = 4 * t := by
    show (BinOp.apply .mul .W64 (x.eval _) (BitVec.ofNat 64 4)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, hx]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hword : wordOf st.data.dmem (addrOf ".LJTI188_0" + BitVec.ofNat 64 (4 * t)) 4 = v.toNat := by
    have hw := wordAt_of_digits (d := m0.dmem) (a := addrOf ".LJTI188_0" + BitVec.ofNat 64 (4 * t))
      (n := 4) (v := v.toNat) (by simpa using v.isLt) fun i hi ↦
        (hbytes i (by simpa using hi)).trans (by
          simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
          apply UInt8.toNat.inj
          simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
          omega)
    rw [← hw.2]
    exact ProverX64V3Clmul.Shim.ProgramNew.wordOf_eq fun i hi ↦ by
      rw [ProverAsm.Model.End.Repr.addr_add,
        jt0_kept hpre hS hA hc (h23.trans rfl) (by omega)]
  have hload : (Sym.loadx 9 0 (.bin .mul .W64 x (.lit 4)) 4).eval (c.envAt k g st.data) =
      BitVec.ofNat 64 v.toNat := by
    show (c.envAt k g st.data).load 9 (0 + _) 4 = _
    rw [hidx, env_load4, hb9, Nat.zero_add]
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
  show Int64.ofBitVec (addrOf ".LJTI188_0" + v.signExtend 64) = _
  rw [hv, armAt_label hp ht]
  rfl

end

end

end ProverX64V3Clmul.Shim.ProgramNew
