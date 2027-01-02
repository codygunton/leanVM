module

public import ProverAsm.Layout.X64.Build.NamedRun
public import ProverX64V3Clmul.Runtime.FirstArrival
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# The build from 1856 on, with the first arrival at each cut (x86-64)

The theorems of the two stretches ask `PlacedBut`, the function but for the instruction at the stretch's end. So they can be taken at the host with data there.

- **`placedBut_mask`**: a placed function is placed but for its directive `c` at the host with data at the address of `c`;
- **`site_first`**: from 1856 the first place at the address of 2009 is the join (`JoinedAt`), or a stop comes before it;
- **`run_2009_first`**: from 2009 the first place at the address of 2656 is the build's end, or a stop comes before it.

The premises on the callees and on the library are those at the host with data at the end (`H'`): a call of one of them does not come to this address before its end. They do not follow from those of the first host.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.DispKit ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Back
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns
open ProverX64V3Clmul.Prove

/-- **The host with data at the address of directive `n`.** -/
public noncomputable abbrev cutHost (H : Host) (n : Nat) : Host := H.mask (AtBad (· = Host.addrOf n))

private def isIns : Option Directive → Bool
  | some (.instr _) => true
  | _ => false

private def isLab : Option Directive → Bool
  | some (.label _) => true
  | _ => false

private theorem ins_of {o : Option Directive} (h : isIns o = true) : ∃ i, o = some (.instr i) := by
  unfold isIns at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

private theorem lab_of {o : Option Directive} (h : isLab o = true) : ∃ l, o = some (.label l) := by
  unfold isLab at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

private theorem code_2009 : ∃ l, CpuProveExecution.code[2009]? = some (.label l) := lab_of (by decide +kernel)

private theorem code_2010 : ∃ i, CpuProveExecution.code[2009 + 1]? = some (.instr i) := ins_of (by decide +kernel)

private theorem code_2656 : ∃ i, CpuProveExecution.code[2656]? = some (.instr i) := ins_of (by decide +kernel)

public section

section
variable [H : Host] {F : List Directive} {k c : Nat}

/-- **A placed function is placed but for its instruction `c` at the host with data at the address of `c`.** -/
theorem placedBut_mask (hp : Placed F k) {i : Instr} (hi : F[c]? = some (.instr i)) {a : Int64} (ha : a = Host.addrOf (k + c)) : @PlacedBut (H.mask (AtBad (· = a))) c F k := by
  subst ha
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hi).1
  have get : ∀ j < F.length, Host.prog[k + j]? = F[j]? := fun j hj ↦ by rw [List.isInfixAt_iff_getElem?.1 hp.1 j hj, List.getElem?_eq_getElem hj]
  have hz : 0 < Host.layout.size (k + c) := instr_size_pos ((get c hc).trans hi)
  have hn : ∀ l, F[c]? ≠ some (.label l) := fun l h ↦ by rw [hi] at h; cases h
  refine .inr ⟨hn, dataOf (Host.layout.size (k + c)), nofun, List.isInfixAt_iff_getElem?.2 fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [List.length_set] at hj
    rw [show (H.mask (AtBad (· = Host.addrOf (k + c)))).prog[k + j]? = _ from maskProg_getElem? (k + j), get j hj, ← List.getElem?_eq_getElem, List.getElem?_eq_getElem hj, Option.map_some]
    unfold maskAt
    by_cases e : c = j
    · subst e
      rw [List.getElem?_set_self hj, ite_eq_left ⟨rfl, hz⟩]
    · rw [List.getElem?_set_ne e, List.getElem?_eq_getElem hj, ite_eq_right fun h ↦ e (Nat.add_left_cancel (addr_unique hz h.2 h.1.symm))]
  · rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    · exact trivial
    · cases hd : F[j] with
      | label l =>
        have h1 : Placed [Kraken.Directive.label l] (k + j) := by
          have h0 : Host.prog[k + j]? = some (.label l) := by rw [get j hj, List.getElem?_eq_getElem hj, hd]
          refine ⟨List.isInfixAt_iff_getElem?.2 fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
          · exact h0
          · have h2 := hp.2 j hj
            rw [hd] at h2
            exact h2
        have h3 : Host.layout.size (k + j) = 0 := by simp [Kraken.Layout.size, (get j hj).trans ((List.getElem?_eq_getElem hj).trans (congrArg some hd))]
        exact (h1.mask (M := AtBad (· = Host.addrOf (k + c))) fun i hi hz ↦ by
          obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
          exact absurd hz (by rw [Nat.add_zero, h3]; exact Nat.lt_irrefl 0)).2 0 Nat.one_pos
      | _ => exact trivial

/-- The same for the address of a label: the instruction after it is data. -/
theorem placedBut_label (hp : Placed F k) {l : Label} (hl : F[c]? = some (.label l)) {i : Instr} (hi : F[c + 1]? = some (.instr i)) : @PlacedBut (H.mask (AtBad (· = Host.addrOf (k + c)))) (c + 1) F k := by
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hl).1
  have hk : Host.prog[k + c]? = some (.label l) := (List.isInfixAt_iff_getElem?.1 hp.1 c hc).trans ((List.getElem?_eq_getElem hc).symm.trans hl)
  refine placedBut_mask hp hi ?_
  rw [← Nat.add_assoc, Host.addrOf_succ hk]
  simp [Kraken.Layout.size, hk]

/-- **No instruction of a placed function is an entry of the library.** -/
theorem instr_noLib (hp : Placed F k) {i : Instr} (hi : F[c]? = some (.instr i)) : ¬ Host.library.entry (Host.addrOf (k + c)) := by
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hi).1
  exact instr_off (((List.isInfixAt_iff_getElem?.1 hp.1 c hc).trans (List.getElem?_eq_getElem hc).symm).trans hi)

/-- The same for a label before an instruction. -/
theorem label_noLib (hp : Placed F k) {l : Label} (hl : F[c]? = some (.label l)) {i : Instr} (hi : F[c + 1]? = some (.instr i)) : ¬ Host.library.entry (Host.addrOf (k + c)) := by
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hl).1
  have hk : Host.prog[k + c]? = some (.label l) := (List.isInfixAt_iff_getElem?.1 hp.1 c hc).trans ((List.getElem?_eq_getElem hc).symm.trans hl)
  have h := instr_noLib hp hi
  rw [← Nat.add_assoc, Host.addrOf_succ hk] at h
  simpa [Kraken.Layout.size, hk] using h

end

section
variable {H H' : Host} {rt₀ rt : Runtime} {S Sr Sd S2 Sm : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {cd kR kL kLin kc km κ : Nat} {m0 : MachineData} {g : Nat → BitVec 64}
  {s st : MachineState} {Stp : MachineState → Prop}

/-- **1856 to 2009: the first place at the address of 2009 is the join, or a stop comes before it.** -/
theorem site_first (hH : H' = cutHost H (cd + 2009)) (hp : @Placed H CpuProveExecution.code cd) [StopOk Stp a] (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR) (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd)
    (hSd : Sd + 768 ≤ S) (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0)) (hA : AtT cd m0 c1856 (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g s) (hbase : s.data.fsBase = H.tp) :
    @FirstAt H (· = @Host.addrOf H (cd + 2009)) (fun st ↦ Stp st ∨ JoinedAt none rt S σ0 T pool wp cell sc a cd tb m0 g s st) s := by
  obtain ⟨_, h9⟩ := code_2009
  obtain ⟨_, h10⟩ := code_2010
  have hb : @PlacedBut H' 2010 CpuProveExecution.code cd := hH ▸ @placedBut_label H _ _ _ hp _ h9 _ h10
  have r := site_named (Stp := Stp) hb hpR hpL hpLin h hL hd hbud hS2 hSd hlin Lo g s hA
  subst hH
  exact (@firstAt_iff H _ _ _ (fun _ e ↦ e ▸ @label_noLib H _ _ _ hp _ h9 _ h10) hbase).2 r

/-- **2009 to 2656: the first place at the address of 2656 is the build's end, or a stop comes before it.** -/
theorem run_2009_first {Q : BitVec 64 × BitVec 64} (hH : H' = cutHost H (cd + 2656)) (hp : @Placed H CpuProveExecution.code cd) [PanicOk Stp a] (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 480 ≤ Sd)
    (hSf : Sd + drainFrame + 8 ≤ S) (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ) (hτ : TausFit a.layout)
    (hfills : FillsRunP Stp rt S cd T pool wp cell tb sc) (h9 : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st) (hbase : st.data.fsBase = H.tp) :
    @FirstAt H (· = @Host.addrOf H (cd + 2656)) (fun st' ↦ Stp st' ∨ st'.pc = @Host.addrOf H (cd + 2656) ∧ @BuildPostRtTabs (@instLabelsOfHost H) rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 st'.data ∧ StackAt Q st'.data) st := by
  obtain ⟨_, h56⟩ := code_2656
  have hb : @PlacedBut H' 2656 CpuProveExecution.code cd := hH ▸ @placedBut_mask H _ _ _ hp _ h56 _ rfl
  have r := (run_2009P (Stp := Stp) hb hpC hpM h hL hd hbud hSf hSr hSm hfree hcpy hcpyM hκ hτ hfills h9).bind (q := fun st' ↦ Stp st' ∨ st'.pc = Host.addrOf (cd + 2656) ∧ BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 st'.data ∧ StackAt Q st'.data)
    fun _ hx ↦ hx.elim (fun hx ↦ .done _ (.inl hx)) fun hx ↦ hx.2.2.mono fun _ h ↦ .inr h
  subst hH
  rw [mask_inst] at r
  simp only [mask_addrOf] at r
  exact (@firstAt_iff H _ _ _ (fun _ e ↦ e ▸ @instr_noLib H _ _ _ hp _ h56) hbase).2 r

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.placedBut_mask
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.site_first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.run_2009_first
