module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Head
public import ProverX64V3Clmul.Shim.ProgramNew.Jump

/-!
# `Program::new`'s check: the jump through `.LJTI188_1`

`jt_step`: at the jump with the opcode's index `t` (`PJt`), the machine jumps to the arm of entry
`t` (`jt_entry`: the table's bytes as at the entry, `JumpTablesOk`'s targets), the check left there
`restT t` (`asmValid_pow`). The loop's ghosts and words carry over unchanged (`loop_next`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew
open ProverAsm.Bus.X64.Coarsen (envAt_vars)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- `.LJTI188_1`, the check's table. -/
theorem jt1_mem : jumpTables[1] ∈ jumpTables := List.getElem_mem (by decide)

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- A cut's ghosts under the empty substitution. -/
theorem gOf_nil_at {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} (j : Nat) :
    gOf [] (c.envAt r.k g d) j = g j :=
  gOf_off rfl

/-- **A leaf into a check's cut**: the loop's ghosts and words unchanged, the check left there
`rest`. -/
theorem loop_next (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {pc j : Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : r.At S A P g st)
    (h0 : A.rs[0]? = some (17, fsz + 8)) (hP : PLoop rt r pc g st.data)
    (hm : Match (A.envAt r.k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (r.k + j))
    (hok : edgeOk2 [] A (chk j) 24 Sy [(0, 0, fsz)] = true)
    (hcv : (A.dirty ++ [(0, 0, fsz)]).all (covered [] [] A (chk j)) = true)
    {rest : (Nat → Nat) → Bool} (hv : asmValid (word r.prog · pc) = rest (word r.prog · pc)) :
    ∃ g', r.At S (chk j) (PChk rt r rest pc) g' st' := by
  have hP1 := ploop_leaf hr hS hA h0 hm (writes_of_edgeOk2 hok) hP
  have hP' : PLoop rt r pc (gOf [] (A.envAt r.k g st.data)) st'.data :=
    PLoop.congr (fun j' _ => gOf_nil_at j') hP1
  exact ⟨_, hA.next (B := chk j) hm hpc (σ := []) (p := 24) hok (fresh2_none (le_of_eq rfl))
    (alias_loop hP') (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr)
    ⟨hP', hv⟩⟩

/-- The arms' labels at their directives. -/
theorem arm_label (hp : Placed code r.k) {t : Nat} (ht : t < 6) (h : t < jumpTables[1].2.length) :
    Int64.ofBitVec (Kraken.label! (jumpTables[1].2[t]'h)).toBitVec =
      Host.addrOf (r.k + armIdx.getD t 0) := by
  match t, ht, h with
  | 0, _, _ => exact hp.label label_102_at
  | 1, _, _ => exact hp.label label_102_at
  | 2, _, _ => exact hp.label label_104_at
  | 3, _, _ => exact hp.label label_126_at
  | 4, _, _ => exact hp.label label_102_at
  | 5, _, _ => exact hp.label label_121_at

/-- The frame's ranges from the jump to the arms. -/
theorem jt_covered : ∀ t < 6,
    (jt.dirty ++ [(0, 0, fsz)]).all (covered [] [] jt (chk (armIdx.getD t 0))) = true := by
  decide +kernel

/-- **The jump through `.LJTI188_1`**: to the arm of the opcode's index `t`. -/
theorem jt_step (hr : r.Ok rt S) (hS : fsz ≤ S) {pc t : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S jt (PJt rt r pc t) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', r.At S (chk (armIdx.getD t 0)) (PChk rt r (restT t) pc) g' st') st := by
  obtain ⟨hP, ht6, h106, z0, z1, z2, h3⟩ := hA.p
  have h23 : g 23 = addrOf gPowTablesLabel := (low_ghosts hA rfl (by decide)).2.2
  have hlen : t < jumpTables[1].2.length := lt_of_lt_of_eq ht6 rfl
  obtain ⟨v, hword, hv⟩ := jt_entry hr hS hA (by decide +kernel) h23 jt1_mem hlen
  have hb10 : (jt.envAt r.k g st.data).base 10 = (Kraken.label! ".LJTI188_1").toBitVec :=
    hA.m.labels _ _ rfl
  have hidx : ((Sym.bin .mul .W64 (.var 106) (.lit 4)).eval (jt.envAt r.k g st.data)).toNat =
      4 * t := by
    show (BinOp.apply .mul .W64 (g 106) (BitVec.ofNat 64 4)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h106, BitVec.toNat_mul, ofNat_lt (by omega), ofNat_lt (by omega),
      Nat.mod_eq_of_lt (Nat.lt_trans (show t * 4 < 2 ^ 40 by omega) (by decide)), Nat.mul_comm]
  have hload : (Sym.loadx 10 0 (.bin .mul .W64 (.var 106) (.lit 4)) 4).eval
      (jt.envAt r.k g st.data) = BitVec.ofNat 64 v.toNat := by
    show (jt.envAt r.k g st.data).load 10 (0 + _) 4 = _
    rw [hidx, load32, hb10, Nat.zero_add]
    exact congrArg _ hword
  have hsx : ((BitVec.ofNat 64 v.toNat).setWidth 32).signExtend 64 = v.signExtend 64 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  refine At2.walk hr.1 hA wJt (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hpc' : st'.pc = Host.addrOf (r.k + armIdx.getD t 0) := by
    rw [hpc]
    show Int64.ofBitVec (BinOp.apply .add .W64 (Kraken.Labels.label! ".LJTI188_1").toBitVec
      (UnOp.apply (.sext .W32) .W64 _)) = _
    rw [hload]
    simp only [BinOp.apply, UnOp.apply, low, ext]
    rw [BitVec.setWidth_eq, hsx]
    exact (congrArg Int64.ofBitVec hv).trans (arm_label hr.1 ht6 hlen)
  exact .done _ (loop_next hr hS hA rfl hP hm hpc' (eJt t ht6) (jt_covered t ht6)
    (asmValid_pow (v := (word r.prog · pc)) z0 z1 z2 h3))

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
