module

public import ProverAsm.Bus.X64.Products.VMessage.Load.StepsState
public import ProverAsm.Bus.X64.Products.VMessage.Load.Walks
public import ProverAsm.Bus.X64.Products.VMessage.Search.Steps
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.Walks

/-!
# `vertical::message`'s task: the group's load

`n_step`: from `sn` (the group not covered) to the group in place `gi` (its 64 rows within the
table) or the padded copy `gp`. `i_step`: the group in place to the block's test `bt`, its 48 slots'
lanes the group's limbs (`Slots`, `slots_in`).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd bsub)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

/-- **Not covered**: the group within the table (to `gi`), else past it (to `gp`). -/
theorem n_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) sn
      (fun g d => LP S values ones eq task m0 j j g d ∧
        Vertical.covered ones (16 * j) (16 * j + 16) = false) g st) :
    Eventually C.tr (fun st =>
      AtL k S values ones eq task m0 gi j j (fun g' => g' 45 = envW m0 4 + BitVec.ofNat 64 (1536 * j) ∧
        64 * j + 64 ≤ values.size ∧ Vertical.covered ones (16 * j) (16 * j + 16) = false) st ∨
      AtL k S values ones eq task m0 gp j j (fun g' => (g' 46).toNat = 64 * j ∧ values.size < 64 * j + 64 ∧
        Vertical.covered ones (16 * j) (16 * j + 16) = false) st) st := by
  obtain ⟨⟨⟨-, hQ⟩, ⟨-, h21, -⟩, -⟩, hnc⟩ := hA.p
  have hj := hQ.grp_lt hpre.2.2.2.1
  have hv := hpre.2.2.2.1
  let env := sn.envAt k g st.data
  have e64 : BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * j) := by
    rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hQ.grp]
    congr 1; ring
  have h26 : g 26 = BitVec.ofNat 64 values.size := by rw [ofNat_toNat64 (g 26), hQ.e26]
  have ec : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 6))
      (BitVec.ofNat 64 63)) (g 26)) = decide (values.size ≤ 64 * j + 63) := by
    rw [e64, addn, h26, ProverAsm.Bus.X64.ProductsInto.bult, toNat_of (by omega), toNat_of (by omega)]
    by_cases h : values.size ≤ 64 * j + 63 <;> simp [h]; omega
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := gcuts) (jt := jt) wN ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 6))
      (BitVec.ofNat 64 63)) (g 26)) = true at c
    rw [ec, decide_eq_true_eq] at c
    refine .done _ (.inr ⟨_, lstep (B := gp) hpre hS hA rfl rfl rfl rfl hm hpc eNp
      (by simp [σNp]) ksB (by decide) rfl (fun r b len hr h => (no_new8 rfl hr h).elim) (fun q hq => by cases hq)
      (fun q hq => by cases hq) rfl ⟨?_, by omega, hnc⟩⟩)
    show (BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 6)).toNat = _
    rw [e64, toNat_of (by omega)]
  · have c := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 6))
      (BitVec.ofNat 64 63)) (g 26)) = false at c
    rw [ec, decide_eq_false_iff_not] at c
    have G45 : gOf σNi env 45 = envW m0 4 + BitVec.ofNat 64 (1536 * j) := by
      show BinOp.apply .sub .W64 (g 30) (BitVec.ofNat 64 1360) = _
      rw [bsub, hQ.r13, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    refine .done _ (.inl ⟨_, lstep (B := gi) (al := [(.var 30, 8, 1360)]) hpre hS hA rfl rfl rfl rfl hm hpc eNi
      (by simp [σNi]) ksS gi_kinds rfl ?_ ?_ (al16_ok rfl h21) rfl ⟨G45, by omega, hnc⟩⟩)
    · intro r b len hr h
      obtain ⟨rfl, rfl, rfl⟩ := new8 (B := gi) rfl hr h
      rw [G45]
      exact vals_obj hpre (by omega) (by decide)
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      show gOf σNi env 30 = (gi.envAt k (gOf σNi env) st'.data).base 8 + BitVec.ofInt 64 1360
      rw [Env.base_eq (show (gi.envAt k (gOf σNi env) st'.data).regions[8]? = some (gOf σNi env 45, 1536) from rfl),
        G45, show gOf σNi env 30 = g 30 from rfl, hQ.r13, show BitVec.ofInt 64 1360 = BitVec.ofNat 64 1360 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The group in place** to the block's test: the slots' lanes are the group's. -/
theorem i_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) gi
      (fun g d => LP S values ones eq task m0 j j g d ∧ (g 45 = envW m0 4 + BitVec.ofNat 64 (1536 * j) ∧
        64 * j + 64 ≤ values.size ∧ Vertical.covered ones (16 * j) (16 * j + 16) = false)) g st) :
    Eventually C.tr (fun st =>
      AtL k S values ones eq task m0 bt j j (fun g' => Slots (Vertical.load values j) g' ∧
        Vertical.covered ones (16 * j) (16 * j + 16) = false) st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, -, -⟩, h45, hin, hnc⟩ := hA.p
  let env := gi.envAt k g st.data
  have hb8 : env.base 8 = envW m0 4 + BitVec.ofNat 64 (1536 * j) := by
    rw [Env.base_eq (show env.regions[8]? = some (g 45, 1536) from rfl), h45]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := gcuts) (jt := jt) wI ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  refine .done _ ⟨_, lstep (B := bt) (al := eqAl) hpre hS hA rfl rfl rfl rfl hm hpc eI σSlots_keys ksS bt_kinds rfl ?_ ?_
    (fun q hq => by cases hq) rfl ⟨fun s hs i hi => ?_, hnc⟩⟩
  · intro r b len hr h
    obtain ⟨rfl, rfl, rfl⟩ := new8 (B := bt) rfl hr h
    show InK S inp (outs m0) labRs m0 _ (gOf (σSlots 8 0) env 23) 80 ∧ 0 < 80
    rw [show gOf (σSlots 8 0) env 23 = g 23 from gOf_none (lookup_none_of_ne fun q hq e => by
      have := σSlots_keys q hq; omega), hQ.e23]
    exact eqh_obj hpre
  · intro q hq
    simp only [eqAl, List.mem_singleton] at hq
    subst hq
    show gOf (σSlots 8 0) env 23 = (bt.envAt k (gOf (σSlots 8 0) env) st'.data).base 8 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (bt.envAt k (gOf (σSlots 8 0) env) st'.data).regions[8]? =
      some (gOf (σSlots 8 0) env 23, 80) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · have hrow : 8 * (4 * (s % 6 / 3) + i) + s / 6 < 64 := by omega
    rw [gOf_some (slots_lookup slotsLookup_8 hs hi), gv_load _ _ _ _ _ (by omega) (by omega) hi,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      lwk_eq (by omega)]
    show env.load 8 (0 + slotOff s i) 8 = _
    rw [val_load hpre (by omega) hB rfl (r := 8) (e := 64 * j + (8 * (4 * (s % 6 / 3) + i) + s / 6))
      (k := s % 3) (by omega) (by omega) (by
        rw [hb8, BitVec.add_assoc, ← BitVec.ofNat_add, slotOff]
        congr 2
        ring)]

end

end

end ProverAsm.Bus.X64.Products.VMessage
