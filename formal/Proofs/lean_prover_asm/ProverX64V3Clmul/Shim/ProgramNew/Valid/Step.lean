module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Arms
public import ProverAsm.Heavy

/-!
# `Program::new`'s check (W2): `ValidStep`

`arm118`: at `.LBB188_118`, slot `15`, then the next instruction (the loop's head at `pc + 1`,
`σNext`: R12 `pc + 1`, the words `8` bytes on) or, past the last one, the IV (`programNewE_ok`).
`valid_step`: from `valid0` (`v0_step`) the loop runs by induction on the instructions left
(`loop_reach`), each instruction through its head (`head_step`), the jump (`jt_step`) and its arm's
checks (`Arms.lean`), to `iv` or `err`. Every bounds check passes from `pc < n ≤ 2^30`: the panics'
blocks `.LBB188_340` (directive 2128) and `.LBB188_341` (2130) are never reached.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew
open ProverAsm.Bus.X64.Coarsen (envAt_vars)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

theorem colG_facts : ∀ i < 13, colG.getD i 0 ≠ 80 ∧ colG.getD i 0 < 93 := by decide

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

theorem gNext_off {env : Env} {j : Nat} (h80 : j ≠ 80) (h93 : j < 93) : gOf σNext env j = env.vars j :=
  gOf_off (lookup_none fun q hq => by
    simp only [σNext, List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨i, -, rfl⟩
    · exact h80
    · dsimp only; omega)

theorem gNext_word {env : Env} {i : Nat} (hi : i < 13) :
    gOf σNext env (93 + i) = (nextSym i).eval env := by
  interval_cases i <;> rfl

/-- What the loop reaches: the check's end. -/
def VOut (rt : Runtime) (S : Nat) (r : Run) (st : MachineState) : Prop :=
  AtAllocFailure st ∨ r.In S iv (PIv rt r) st ∨ r.In S err (PErr rt r) st

/-- What an instruction's checks reach: the check's end or the next instruction's head. -/
def NextOut (rt : Runtime) (S : Nat) (r : Run) (pc : Nat) (st : MachineState) : Prop :=
  VOut rt S r st ∨ ∃ g, r.At S head (PLoop rt r (pc + 1)) g st

/-- **`.LBB188_118`**: slot `15`, then the next instruction or the IV. -/
theorem arm118 (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (chk label_118Offset) (PChk rt r rest118 pc) g st) :
    Eventually (step1 Host.exe) (NextOut rt S r pc) st := by
  obtain ⟨hP, hv⟩ := hA.p
  have hL := hP.g
  obtain ⟨hv0, hp2, h30, hpc, h80, h81, hcol, hel, hall⟩ := hP
  have hadd : BinOp.apply .add .W64 (g 80) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (pc + 1) := by
    rw [h80]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_one]
  have hn64 : r.prog.length < 2 ^ 64 := lt_of_le_of_lt h30 (by decide)
  have hp64 : pc + 1 < 2 ^ 64 := lt_of_le_of_lt (show pc + 1 ≤ 2 ^ 30 by omega) (by decide)
  -- the instruction valid exactly when slot `15` is zero
  have hval : word r.prog 15 pc = 0 → asmValid (word r.prog · pc) = true := fun h => by
    rw [hv]; show (word r.prog 15 pc == 0) = true; rw [h]; rfl
  have hlast : ∀ p < pc + 1, word r.prog 15 pc = 0 → asmValid (word r.prog · p) = true :=
    fun p hp h => by
      rcases Nat.lt_or_ge p pc with hlt | hge
      · exact hall p hlt
      · obtain rfl : p = pc := by omega
        exact hval h
  refine At2.walk hr.1 hA w118 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, hc, hpc'⟩ => ?_,
    fun st' ⟨hm, hc, hpc'⟩ => ?_, fun st' ⟨hm, hc, hpc'⟩ => ?_, fun st' ⟨hm, hc, hpc'⟩ => ?_,
    trivial⟩
  · -- `15 n + pc < 16 n`
    have c1 : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 81) (g 80)) (g 40)) = true := hc.1
    rw [hL.bound81] at c1
    cases c1
  · -- slot `15` nonzero
    have h15 := word_ne hA.p.1 (i := 12) (s := 15) (ρ := 23) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.1
    exact .done _ (.inl (.inr (.inr (loop_err hr hS hA ⟨rfl, by decide +kernel⟩ hA.p.1 hm hpc'
      e118e (by decide +kernel)
      (by rw [hv]; show (word r.prog 15 pc == 0) = false; simpa using h15)))))
  · -- the next instruction
    have h15 := word_zero hA.p.1 (i := 12) (s := 15) (ρ := 23) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.2.1
    have c1 : (!CmpOp.apply .eq .W64 (g 30) (BinOp.apply .add .W64 (g 80) (BitVec.ofNat 64 1))) =
        true := hc.1
    rw [hadd, hL.g30, cmp_eq_ofNat hn64 hp64] at c1
    have hne : r.prog.length ≠ pc + 1 := by simpa using c1
    have hok := e118h
    have hlow : ∀ j, j ≠ 80 → j < 93 →
        gOf σNext ((chk label_118Offset).envAt r.k g st.data) j = g j :=
      fun j h1 h2 => gNext_off h1 h2
    have hv1 := pv0_leaf hr hS hA rfl hm (writes_of_edgeOk2 hok) hv0
    have hP' : PLoop rt r (pc + 1) (gOf σNext ((chk label_118Offset).envAt r.k g st.data)) st'.data := by
      refine ⟨PValid0.congr (fun j hj => hlow j (by omega) (by omega)) hv1, hp2, h30, by omega,
        hadd, by rw [hlow 81 (by decide) (by decide)]; exact h81, fun i hi => ?_, fun i hi => ?_,
        fun p hp => hlast p hp h15⟩
      · obtain ⟨c80, c93⟩ := colG_facts i hi
        rw [hlow _ c80 c93, hlow 31 (by decide) (by decide)]
        exact hcol i hi
      · obtain ⟨c80, c93⟩ := colG_facts i hi
        rw [gNext_word hi, hlow _ c80 c93]
        show BinOp.apply .add .W64 (g (colG.getD i 0))
          (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 80) (BitVec.ofNat 64 1))
            (BitVec.ofNat 64 8)) = g (colG.getD i 0) +
          BinOp.apply .add .W64 (g 80) (BitVec.ofNat 64 1) * 8#64
        simp only [BinOp.apply, low_W64, ext_W64]
    obtain ⟨h17, h5, h23⟩ := low_ghosts hA rfl (by decide)
    refine .done _ (.inr ⟨_, hA.next (B := head) hm hpc' (σ := σNext) (p := 11)
      (lim := [(0, 0, fsz)]) hok
      (fresh_words hr hS hP' (by rw [hlow 17 (by decide) (by decide)]; exact h17)
        (by rw [hlow 5 (by decide) (by decide)]; exact h5)
        (by rw [hlow 23 (by decide) (by decide)]; exact h23))
      (alias_loop hP') (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) hP'⟩)
  · -- the last instruction: every one valid, to the IV
    have h15 := word_zero hA.p.1 (i := 12) (s := 15) (ρ := 23) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.2.1
    have c1 : (!CmpOp.apply .eq .W64 (g 30) (BinOp.apply .add .W64 (g 80) (BitVec.ofNat 64 1))) =
        false := hc.1
    rw [hadd, hL.g30, cmp_eq_ofNat hn64 hp64] at c1
    have heq : r.prog.length = pc + 1 := by simpa using c1
    exact .done _ (.inl (.inr (.inl (to_iv hr hS hA ⟨rfl, by decide +kernel⟩ hv0 hm hpc'
      e118i (by decide +kernel)
      (programNewE_ok hv0.1 hp2 h30 fun p hp => hlast p (by omega) h15)))))

/-- From a check's step to its next cut, then on. -/
theorem chk_then {j pc : Nat} {rest : (Nat → Nat) → Bool} {st : MachineState}
    (h : Eventually (step1 Host.exe) (ChkOut rt S r j rest pc) st)
    (k : ∀ g st, r.At S (chk j) (PChk rt r rest pc) g st →
      Eventually (step1 Host.exe) (NextOut rt S r pc) st) :
    Eventually (step1 Host.exe) (NextOut rt S r pc) st :=
  h.bind fun _ h1 => h1.elim (fun he => .done _ (.inl (.inr (.inr he)))) fun ⟨g, hA⟩ => k g _ hA

/-- **An instruction's checks from its arm**, the opcode's index `t`. -/
theorem from_arm (hr : r.Ok rt S) (hS : fsz ≤ S) {pc t : Nat} (ht : t < 6) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : r.At S (chk (armIdx.getD t 0)) (PChk rt r (restT t) pc) g st) :
    Eventually (step1 Host.exe) (NextOut rt S r pc) st := by
  have from106 : ∀ g st, r.At S (chk label_106Offset) (PChk rt r rest106 pc) g st →
      Eventually (step1 Host.exe) (NextOut rt S r pc) st :=
    fun _ _ h => chk_then (arm106 hr hS h) fun _ _ h => arm118 hr hS h
  have from102 : ∀ g st, r.At S (chk label_102Offset) (PChk rt r rest102 pc) g st →
      Eventually (step1 Host.exe) (NextOut rt S r pc) st :=
    fun _ _ h => chk_then (arm102 hr hS h) fun _ _ h => chk_then (arm104 hr hS h) from106
  interval_cases t
  · rw [show armIdx.getD 0 0 = label_102Offset from rfl, show restT 0 = rest102 from rfl] at hA
    exact from102 _ _ hA
  · rw [show armIdx.getD 1 0 = label_102Offset from rfl, show restT 1 = rest102 from rfl] at hA
    exact from102 _ _ hA
  · rw [show armIdx.getD 2 0 = label_104Offset from rfl, show restT 2 = rest104 from rfl] at hA
    exact chk_then (arm104 hr hS hA) from106
  · rw [show armIdx.getD 3 0 = label_126Offset from rfl, show restT 3 = rest126 from rfl] at hA
    exact chk_then (arm126 hr hS hA) from106
  · rw [show armIdx.getD 4 0 = label_102Offset from rfl, show restT 4 = rest102 from rfl] at hA
    exact from102 _ _ hA
  · rw [show armIdx.getD 5 0 = label_121Offset from rfl, show restT 5 = rest121 from rfl] at hA
    exact chk_then (arm121 hr hS hA) fun _ _ h => arm118 hr hS h

/-- **The check's loop**, by induction on the instructions left. -/
theorem loop_reach (hr : r.Ok rt S) (hS : fsz ≤ S) :
    ∀ b pc g st, r.prog.length - pc ≤ b → r.At S head (PLoop rt r pc) g st →
      Eventually (step1 Host.exe) (VOut rt S r) st := by
  intro b
  induction b with
  | zero =>
    intro pc g st hb hA
    have := hA.p.2.2.2.1
    omega
  | succ b ih =>
    intro pc g st hb hA
    have hlt := hA.p.2.2.2.1
    refine (head_step hr hS hA).bind fun st1 h1 => ?_
    rcases h1 with he | ⟨t, g1, hJ⟩
    · exact .done _ (.inr (.inr he))
    refine (jt_step hr hS hJ).bind fun st2 ⟨g2, hC⟩ => ?_
    refine (from_arm hr hS hJ.p.2.1 hC).bind fun st3 h3 => ?_
    rcases h3 with hv | ⟨g3, hH⟩
    · exact .done _ hv
    · exact ih (pc + 1) g3 st3 (by omega) hH

/-- **W2, `ValidStep`**: the check, from `valid0` to `iv` or `err`. -/
theorem valid_step (hS : fsz ≤ S) : ValidStep rt S := by
  intro r hr g st hA
  refine (v0_step hr hS hA).bind fun st1 h1 => ?_
  rcases h1 with he | ⟨g1, hH⟩
  · exact .done _ (.inr (.inr he))
  · exact loop_reach hr hS _ 0 g1 st1 le_rfl hH

end

end

#guard_axioms valid_step

end ProverX64V3Clmul.Shim.ProgramNew.Valid
