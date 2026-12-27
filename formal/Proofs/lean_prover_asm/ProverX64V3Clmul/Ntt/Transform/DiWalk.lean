module

public import ProverX64V3Clmul.Ntt.Transform.HiWalk
public import ProverX64V3Clmul.Ntt.Transform.PoInline
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.HiWalk
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s deep pass, the inline call: the walk to the closure

With one task or one thread the code calls the deep pass's closure on its own thread, with all tasks.

- `di_enter`: from 1149 to the closure's entry, with the return address 1156.
- `deep_entry`: the closure's entry is the job's trampoline, at its placement.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs (vtEntry)

set_option Elab.async false

@[expose] public section

/-- The closure's label. -/
def deepLabel : Label := (transformVtables.lookup deepInPlaceVtableLabel).getD ""

sym_walk wDiS := run AdditiveNttF64Transform.code jt [1156] 1149 inlS

/-- **The leaf of the walk from 1149**: at the closure's entry, RSP the frame's base, RDI the environment, RSI `0`, RDX
the number of tasks. The one write is the return address. -/
def diGood (lf : Leaf) : Bool :=
  decide (lf.stop = .call deepLabel 1156) && decide (lf.S.reg .rsp = some (.ptr 0 0)) &&
    decide (lf.S.reg .rdi = some (.ptr 0 128)) && decide (lf.S.reg .rsi = some (.lit 0)) &&
    decide (lf.S.reg .rdx = some (.reg .r14)) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun r => decide (lf.S.reg r = some (.reg r))) &&
    writesWithin lf.S limRet

end

public section

theorem deep_code_0 : ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code[0]? = some (.label deepLabel) := by
  decide +kernel

/-- **The job's trampoline** is the closure's first directive. -/
theorem deep_entry [Host] {k : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code k) :
    vtEntry deepInPlaceVtableLabel = Host.addrOf (k + 0) := hk.label deep_code_0

/-- **From 1149 to the closure's entry**, `B` the frame's base. -/
theorem di_enter [Host] {k : Nat} (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    {B : BitVec 64} (hnw : NoWrap B 632) (hm : Mapped st.data.dmem B 632) (hpc : st.pc = Host.addrOf (k + 1149))
    (hsp : rspOf st.data = B + 8#64) (h14 : 0 < (reg st.data .r14).toNat) :
    Eventually (step1 Host.exe) (fun s => s.pc = vtEntry deepInPlaceVtableLabel ∧
      retOf s.data = Host.addrOf (k + 1156) ∧ rspOf s.data = B ∧ reg s.data .rdi = B + 128#64 ∧ reg s.data .rsi = 0 ∧
      reg s.data .rdx = reg st.data .r14 ∧
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg s.data r = reg st.data r) ∧ s.data.df = st.data.df ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (InRange B 8)) st := by
  generalize hE : Env.ofMachine st.data [(B, 632)] (fun _ => 0) (Host.addrOf (k + 1156)).toBitVec = E
  have hwf : E.WFRo := by
    subst hE
    have h : (Env.ofMachine st.data [(B, 632)] (fun _ => 0) (Host.addrOf (k + 1156)).toBitVec).WF :=
      Env.wf_of ⟨⟨hm, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
    exact h.toWFRo
  have hm0 : Match E inlS st.data := by
    subst hE
    exact match_ofMachine ⟨rfl, trivial⟩ ⟨hsp, trivial⟩ trivial trivial trivial
  have hne : noTaskB.eval E = false := by
    subst hE
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r14) (reg st.data .r14)) (BitVec.ofNat 64 0) = false
    rw [cmp_eq_nat]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact decide_eq_false (Nat.pos_iff_ne_zero.mp h14)
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run AdditiveNttF64Transform.code jt [1156] 1149 inlS = some lv ∧
      (lv.all fun lf => (decide (lf.stop = .at 1156) || decide (lf.stop = .call deepLabel 1156)) &&
        (diGood lf || decide ((noTaskB, true) ∈ lf.conds))) = true := ⟨_, wDiS, by decide +kernel⟩
  have hok := fun lf hlf => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hok lf hlf))
  refine walk_cases hk hw hwf (fun lf hlf => ?_) hpc hm0 fun lf hlf s h' => ?_
  · have h := (hok lf hlf).1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · rw [h]
      trivial
    · rw [h]
      subst hE
      rfl
  obtain ⟨hms, hcs, hpc'⟩ := h'
  have hg := (hok lf hlf).2
  rw [Bool.or_eq_true, decide_eq_true_eq] at hg
  have hg : diGood lf = true := hg.resolve_right fun h => by
    have h : noTaskB.eval E = true := mem_of_allOf hcs h
    rw [hne] at h
    cases h
  simp only [diGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := hg
  rw [g1] at hpc'
  subst hE
  refine .done _ ⟨hpc'.1, hpc'.2, (hms.regs .rsp _ g2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _),
    hms.regs .rdi _ g3, hms.regs .rsi _ g4, hms.regs .rdx _ g5,
    fun r hr => hms.regs r _ (of_decide_eq_true (List.all_eq_true.mp g6 r hr)), hms.df, hms.kept_ro hwf, ?_⟩
  refine (hms.sameOutside_within hwf g7).mono fun a ⟨x, hx, b, sz, hb, h1, h2⟩ => ?_
  simp only [limRet, List.mem_singleton] at hx
  subst hx
  have hb1 : some (B, 632) = some (b, sz) := hb
  cases hb1
  exact inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2

end

#guard_axioms di_enter

end ProverX64V3Clmul.Ntt.Transform
