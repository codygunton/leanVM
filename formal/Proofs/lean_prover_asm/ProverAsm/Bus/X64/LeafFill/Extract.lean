module

public import ProverAsm.Runtime.AtomicLoad
public import ProverAsm.Bus.X64.LeafFill.After

/-!
# `LeafBlock::fill`: the flag's extraction

`ex_step`: `vextractps $2, %xmm0, %r10d`, which the symbolic executor does not step, by hand on Kraken's semantics; then the code to the
head of the rows' loop (`sh`). Before the first row RCX has the rows that the lanes did, which the code skips then.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)

set_option Elab.async false

@[expose] public section

/-- **At the rows' loop**, before row `dn + j`, `w` rows to skip. -/
structure ShQ (x : Ctx) (j w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g4 : g 4 = BitVec.ofNat 64 x.z0
  g30 : g 30 = BitVec.ofNat 64 x.n
  tm : TmG x g
  kg : KG x g
  g150 : g 150 = x.op + BitVec.ofNat 64 (24 * x.n)
  g153 : g 153 = x.tp + BitVec.ofNat 64 (48 * x.T)
  g154 : g 154 = BitVec.ofNat 64 (if x.lb.onto then 1 else 0)
  skip : w = 0 ∨ w = x.dn ∧ j = 0
  le : x.dn + j ≤ x.n
  g156 : g 156 = BitVec.ofNat 64 w
  g151 : g 151 = BitVec.ofNat 64 (x.dn + j - w)
  g155 : g 155 = x.op + BitVec.ofNat 64 (24 * (x.dn + j - w))
  g152 : g 152 = gWord (x.z0 + x.dn + j)
  sl : SlotsAt d.dmem x.op (x.rowsA j).1

end

public section

section
variable [Host] {k : Nat} {x : Ctx} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem code_674 : [.instr (.avx .W64 .W128 (.vextractps (.reg (.low .r10 .W32)) (.xmm .mm0) (.int64 2)))].IsInfixAt
    ProverX64V3Clmul.Bus.LeafBlockFill.code 674 := by
  rw [List.isInfixAt_iff_getElem?]
  intro i h
  match i, h with
  | 0, _ =>
    show ProverX64V3Clmul.Bus.LeafBlockFill.code[674]? =
      some (.instr (.avx .W64 .W128 (.vextractps (.reg (.low .r10 .W32)) (.xmm .mm0) (.int64 2))))
    decide +kernel

omit [Host] in
/-- The third dword of a vector is the low half of its second word. -/
theorem dword2 {v : BitVec 128} {b : BitVec 64} (h : lane64 v 1 = b) : ((v.lane 32 2).zeroExtend 32).toNat % 2 = b.toNat % 2 := by
  have h1 := congrArg BitVec.toNat h
  simp only [lane64, BitVec.lane, BitVec.extractLsb'_toNat, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, Nat.shiftRight_eq_div_pow] at h1 ⊢
  omega

omit [Host] in
theorem bit32 (w : BitVec 64) : BinOp.apply .and .W32 w (BitVec.ofNat 64 1) = BitVec.ofNat 64 (w.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 1 % 2 ^ 64 % 2 ^ 32 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The extraction's step.** -/
theorem ex_one {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) (hA : At k x none ex (ExQ x) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none ex2 (fun g d ↦ ExQ x g d ∧ (g 60).toNat % 2 = (g 49).toNat % 2) g' st') st := by
  obtain ⟨m, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 674) := hA.pc
  subst hpc
  let w : BitVec 64 := (((m.zmms.get (AvxReg.xmm .mm0)).lane 32 2).zeroExtend 32).setWidth 64
  have hw : w.toNat % 2 = (g 49).toNat % 2 := by
    have hv := (hA.m.getV (r := AvxReg.xmm .mm0) (ls := [.var 73, .var 49]) rfl) 1 (by decide)
    have h1 := dword2 hv
    have h2 := (((m.zmms.get (AvxReg.xmm .mm0)).lane 32 2).zeroExtend 32).isLt
    have h3 : w.toNat = (((m.zmms.get (AvxReg.xmm .mm0)).lane 32 2).zeroExtend 32).toNat := by
      show (BitVec.setWidth 64 _).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [h3]
    exact h1
  have hne : ∀ j, j ≠ 60 → setG g 60 w j = g j := fun j hj ↦ setG_ne hj
  have hA' : At k x none ex (ExQ x) (setG g 60 w) ⟨m, Host.addrOf (k + 674)⟩ := by
    exact hA.update (by decide) (by decide) (by decide +kernel) hA.p.2
  have hok : eOk [] ex ex2 [] 8 [] (ex.S.setReg .r10 (some (.var 60))) [] = true := by decide +kernel
  refine hr.heap.acc.run _ _ (.step _ _ (step1Acc_of_interp (code_674.trans hp.1 (by decide))
    (post := fun st' ↦ st' = ⟨{ m with regs := m.regs.set64 .r10 w }, Host.addrOf (k + 675)⟩) ?_) fun st' h ↦ .done _ ⟨gOf [] (ex.envAt k (setG g 60 w) m), ?_⟩)
  · exact rfl
  · subst h
    have hm := hA'.m.set64 .r10 (v := some (.var 60)) (x := w) fun u hu ↦ by cases hu; rfl
    exact edge0 (B := ex2) hx hA' hm rfl hok rfl rfl fun hS ↦ ⟨hA'.p.2, hw⟩

/-- **To the rows' loop.** -/
theorem ex_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) (hA0 : At k x none ex (ExQ x) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none sh (ShQ x 0 x.dn) g' st') st := by
  refine (ex_one hr hp hx hA0).bindR fun st ⟨g, hA⟩ ↦ ?_
  obtain ⟨-, ⟨⟨h4, h30, hT, hK, hsl⟩, h152, h155, h153, h150, h59⟩, h60⟩ := hA.p
  refine hA.walk hr hp hx wEx ⟨trivial, trivial⟩ ⟨fun st' h ↦ ?_, trivial⟩
  refine .done _ ⟨gOf sEx (ex2.envAt k g st.data), edge0 (B := sh) hx hA h.1 h.2.2 eExS rfl rfl fun hS ↦
    ⟨z0_word hx h4, h30, hT, hK, h150, h153, ?_, .inr ⟨rfl, rfl⟩, ?_, h59, ?_, ?_, h152, hS.slots hx lanes_size hsl⟩⟩
  · show BinOp.apply .and .W32 (g 60) (BitVec.ofNat 64 1) = _
    rw [bit32, h60, hK.2.2.2]
  · show 4 * (x.n / 4) + 0 ≤ x.n; omega
  · show BitVec.ofNat 64 0 = _
    congr 1; omega
  · rw [show x.dn + 0 - x.dn = 0 by omega]
    exact h155.trans (BitVec.add_zero _).symm

end

end

end ProverAsm.Bus.X64.LeafFill
