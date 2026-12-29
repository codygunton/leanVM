module

public import ProverAsm.Bus.X64.TableInputs.Scaled.First
public import ProverAsm.Bus.X64.TableInputs.Scaled.Second
public import ProverAsm.Bus.X64.TableInputs.Scaled.Last
import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Entry
import ProverAsm.Runtime.Mono
import ProverX64V3Clmul.Hints.Words
import ProverAsm.Heavy

/-!
# `BusForm::scaled` meets its contract

`scaledSpec`: rustc's `<leaf::BusForm>::scaled` meets `Contract.Bus.TableInputs.ScaledSpec`, `malloc` meeting its own.
-/

namespace ProverAsm.Bus.X64.TableInputs.Scaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.TableInputs ProverAsm.Bus.X64.Sret
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverX64V3Clmul.Bus.BusFormScaled (code)

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {f : BusForm} {w : E} {cp pp : BitVec 64}
  {m0 : MachineData}

/-- **At the entry.** -/
theorem at_entry (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0) :
    AtS k rt S fsz 72 σ0 m0 entry (fun _ ↦ []) (fun _ _ ↦ True) (entryG m0 fsz labs) ⟨m0, Host.addrOf k⟩ := by
  have hb : Bases (m0 := m0) (entryG m0 fsz labs) :=
    ⟨(entryG_low (by decide)).trans (fixedG_reg m0 fsz .rsi), (entryG_low (by decide)).trans (fixedG_reg m0 fsz .rdx),
      by unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl,
      by unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl⟩
  refine Ctx.atS (rest := [(4, 72), (3, 24)]) (labs := labs) (lw := labW) (ret := 21) (rs := [2, 3, 4, 5]) (bd := []) C
    (regs_flat C hb rfl rfl rfl) (fun wr hw i hi ↦ ?_) (fun _ hq ↦ nomatch hq) rfl trivial
  have hb4 : ((Cut2.entry fsz [(5, 72), (4, 72), (3, 24)] labs labW 21 [2, 3, 4, 5]).envAt k
      (entryG m0 fsz labs) m0).base 4 = gotAddr "malloc" := entry_label_base (j := 0) (by decide)
  have hb5 : ((Cut2.entry fsz [(5, 72), (4, 72), (3, 24)] labs labW 21 [2, 3, 4, 5]).envAt k
      (entryG m0 fsz labs) m0).base 5 = tabA := entry_label_base (j := 1) (by decide)
  simp only [labW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · simp only at hi ⊢
    rw [hb4, Nat.zero_add]
    have h := ProverX64V3Clmul.Hints.get?_of_wordAt (C.rtPre.2.2.2.2.1.1 _ got_mem).1 hi
    refine h.trans ?_
    show some _ = some (Sym.byteOf (Kraken.label! "malloc").toBitVec i)
    rw [Sym.byteOf, Nat.pow_mul]
  · simp only at hi ⊢
    rw [hb5, Nat.zero_add, I.tab i (by simp [reduceNibbles]; omega), BalanceCallees.FoldHalves.tab0_byte i hi]
    rfl
  · simp only at hi ⊢
    rw [hb5, I.tab (8 + i) (by simp [reduceNibbles]; omega), BalanceCallees.FoldHalves.tab1_byte i hi]
    rfl

/-- Where a run ends: the return, or the stop of a failed allocation. -/
abbrev Fin (rt : Runtime) (S : Nat) (σ0 : RtState) (f : BusForm) (w : E) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ScaledPost rt S σ0 f w m0 st.data) ∨ AllocStop st

/-- **From the constant on.** -/
theorem fin_run (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtS k rt S fsz 72 σ0 m0 fin (bl2 f) (PF f w) g st) :
    Eventually (step1 Host.exe) (Fin rt S σ0 f w m0) st :=
  Eventually.bind (fin_step hp C I hA) fun _ ⟨_, h⟩ ↦ (rqf_step hp C I h).mono fun _ h ↦ .inl h

theorem z2_run (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtS k rt S fsz 72 σ0 m0 z2 (bl1 f) (PK f w true) g st) :
    Eventually (step1 Host.exe) (Fin rt S σ0 f w m0) st :=
  Eventually.bind (z2_step hp C I hA) fun _ ⟨_, h⟩ ↦ fin_run hp C I h

/-- **The second loop**, by its countdown. -/
theorem loop2_run (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0) :
    ∀ (N : Nat) {g : Nat → BitVec 64} {st : MachineState}, (g 28).toNat ≤ N →
      AtS k rt S fsz 72 σ0 m0 hd2 (bl2 f) (PH2 f w pp) g st → Eventually (step1 Host.exe) (Fin rt S σ0 f w m0) st := by
  intro N
  induction N with
  | zero =>
    intro g st hN hA
    obtain ⟨σ, -, -, i, hL⟩ := id hA.p
    obtain ⟨-, -, -, -, -, hi, -, h28, -⟩ := hL
    omega
  | succ N ih =>
    intro g st hN hA
    refine Eventually.bind (hd2_step hp C I hA) fun _ ⟨g', h, e⟩ ↦ ?_
    refine Eventually.bind (rq2_step hp C I h) fun _ h ↦ ?_
    rcases h with ⟨g2, h, hlt⟩ | ⟨g2, h⟩
    · exact ih (by rw [e] at hlt; omega) h
    · exact fin_run hp C I h

/-- **From the second allocation on.** -/
theorem nk_run (hp : Placed code k) (hmal : MallocSpec rt Sc) (hSc : Sc + fsz ≤ S)
    (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtS k rt S fsz 72 σ0 m0 nk (bl1 f) (PK f w false) g st) :
    Eventually (step1 Host.exe) (Fin rt S σ0 f w m0) st := by
  refine Eventually.bind (nk_step hp hmal hSc C I hA) fun _ ⟨_, h⟩ ↦ ?_
  refine Eventually.bind (pm2_step hp C I h) fun _ h ↦ ?_
  rcases h with h | ⟨g2, h⟩
  · exact .done _ (.inr h)
  · exact loop2_run hp C I _ le_rfl h

/-- **The first loop**, by its countdown. -/
theorem loop1_run (hp : Placed code k) (hmal : MallocSpec rt Sc) (hSc : Sc + fsz ≤ S)
    (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0) :
    ∀ (N : Nat) {g : Nat → BitVec 64} {st : MachineState}, (g 28).toNat ≤ N →
      AtS k rt S fsz 72 σ0 m0 hd1 (bl1 f) (PH1 f w cp) g st → Eventually (step1 Host.exe) (Fin rt S σ0 f w m0) st := by
  intro N
  induction N with
  | zero =>
    intro g st hN hA
    obtain ⟨σ, -, -, i, hL⟩ := id hA.p
    obtain ⟨-, -, -, -, hi, -, h28, -⟩ := hL
    omega
  | succ N ih =>
    intro g st hN hA
    refine Eventually.bind (hd1_step hp C I hA) fun _ ⟨g', h, e⟩ ↦ ?_
    refine Eventually.bind (rq1_step hp C I h) fun _ h ↦ ?_
    rcases h with ⟨g2, h, hlt⟩ | ⟨g2, h⟩ | ⟨g2, h⟩
    · exact ih (by rw [e] at hlt; omega) h
    · exact nk_run hp hmal hSc C I h
    · exact z2_run hp C I h

/-- **`BusForm::scaled` meets its contract**, `malloc` meeting its own for `Sc` bytes of stack. -/
theorem scaledSpec (hp : Placed code k) (hmal : MallocSpec rt Sc) (hSc : Sc + fsz ≤ S) : ScaledSpec rt S := by
  intro σ0 f w cp pp m0 hpre
  have hS : fsz ≤ S := by omega
  have C := ctx_of hS hpre
  have I := inp_of hS hpre
  have hl : Kraken.label! scaledLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.mono (p := Fin rt S σ0 f w m0) ?_ fun _ h ↦ h.imp_right fun h ↦ ⟨h.atStop, h⟩
  refine Eventually.bind (entry_step hp hmal hSc C I (at_entry C I)) fun _ h ↦ ?_
  rcases h with ⟨g, h⟩ | ⟨g, h⟩ | ⟨g, h⟩
  · refine Eventually.bind (pm1_step hp C I h) fun _ h ↦ ?_
    rcases h with h | ⟨g2, h⟩
    · exact .done _ (.inr h)
    · exact loop1_run hp hmal hSc C I _ le_rfl h
  · exact nk_run hp hmal hSc C I h
  · exact z2_run hp C I h

end

#guard_axioms scaledSpec

end ProverAsm.Bus.X64.TableInputs.Scaled
