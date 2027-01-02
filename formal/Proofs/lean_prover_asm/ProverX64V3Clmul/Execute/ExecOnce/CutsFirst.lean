module

public import ProverAsm.Layout.X64.Build.NamedRun
public import ProverX64V3Clmul.Runtime.FirstArrival
public import ProverX64V3Clmul.Runtime.BodyOff
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# The build from 1856 on, with the first arrival at each cut (x86-64)

The theorems of the two stretches ask `PlacedBut`, the function but for the instruction at the stretch's end. So they can be taken at the host with data there.

- **`placedBut_mask`**: a placed function is placed but for its directive `c` at the host with data at the address of `c`;
- **`site_first`**: from 1856 the first place at the address of 2009 is the join (`JoinedAt`), or a stop comes before it;
- **`run_2009_first`**: from 2009 the first place at the address of 2656 is the build's end, or a stop comes before it.

- **`FirstCuts`**, **`firstCuts_of`**: three cuts on one execution, each at the first place at its address, from the three stretches.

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

private theorem code_1856 : ∃ i, CpuProveExecution.code[1856]? = some (.instr i) := ins_of (by decide +kernel)

private theorem code_2009 : ∃ l, CpuProveExecution.code[2009]? = some (.label l) := lab_of (by decide +kernel)

private theorem code_2010 : ∃ i, CpuProveExecution.code[2009 + 1]? = some (.instr i) := ins_of (by decide +kernel)

private theorem code_2656 : ∃ i, CpuProveExecution.code[2656]? = some (.instr i) := ins_of (by decide +kernel)

public section

section
variable [H : Host] {F : List Directive} {k c : Nat}

/-- **A placed function is placed but for its instruction `c` at the host with data at `M`**, if of its instructions only `c` is in `M`. -/
theorem placedBut_masked {M : Nat → Prop} [DecidablePred M] (hp : Placed F k) {i : Instr} (hi : F[c]? = some (.instr i)) (hM : M (k + c)) (hM' : ∀ j < F.length, j ≠ c → 0 < Host.layout.size (k + j) → ¬ M (k + j)) : @PlacedBut (H.mask M) c F k := by
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hi).1
  have get : ∀ j < F.length, Host.prog[k + j]? = F[j]? := fun j hj ↦ by rw [List.isInfixAt_iff_getElem?.1 hp.1 j hj, List.getElem?_eq_getElem hj]
  have hz : 0 < Host.layout.size (k + c) := instr_size_pos ((get c hc).trans hi)
  have hn : ∀ l, F[c]? ≠ some (.label l) := fun l h ↦ by rw [hi] at h; cases h
  refine .inr ⟨hn, dataOf (Host.layout.size (k + c)), nofun, List.isInfixAt_iff_getElem?.2 fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [List.length_set] at hj
    rw [show (H.mask M).prog[k + j]? = _ from maskProg_getElem? (k + j), get j hj, ← List.getElem?_eq_getElem, List.getElem?_eq_getElem hj, Option.map_some]
    unfold maskAt
    by_cases e : c = j
    · subst e
      rw [List.getElem?_set_self hj, ite_eq_left ⟨hM, hz⟩]
    · rw [List.getElem?_set_ne e, List.getElem?_eq_getElem hj, ite_eq_right fun h ↦ hM' j hj (Ne.symm e) h.2 h.1]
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
        exact (h1.mask (M := M) fun i hi hz ↦ by
          obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
          exact absurd hz (by rw [Nat.add_zero, h3]; exact Nat.lt_irrefl 0)).2 0 Nat.one_pos
      | _ => exact trivial

/-- **It is so at the host with data at the address of `c`.** -/
theorem placedBut_mask (hp : Placed F k) {i : Instr} (hi : F[c]? = some (.instr i)) {a : Int64} (ha : a = Host.addrOf (k + c)) : @PlacedBut (H.mask (AtBad (· = a))) c F k := by
  subst ha
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hi).1
  have hz : 0 < Host.layout.size (k + c) := instr_size_pos (((List.isInfixAt_iff_getElem?.1 hp.1 c hc).trans (List.getElem?_eq_getElem hc).symm).trans hi)
  exact placedBut_masked hp hi rfl fun j _ hj hz' h ↦ hj (Nat.add_left_cancel (addr_unique hz' hz h))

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

/-- **`prove_execution` at the host with data at the end of each of its stretches**: 1856, 2009 and 2656. -/
theorem execution_cuts {H H' : Host} {cd : Nat} (hp : @Placed H CpuProveExecution.code cd) : (H' = cutHost H (cd + 1856) → PlacedBut 1856 CpuProveExecution.code cd) ∧
    (H' = cutHost H (cd + 2009) → PlacedBut 2010 CpuProveExecution.code cd) ∧ (H' = cutHost H (cd + 2656) → PlacedBut 2656 CpuProveExecution.code cd) := by
  obtain ⟨_, h18⟩ := code_1856
  obtain ⟨_, h9⟩ := code_2009
  obtain ⟨_, h10⟩ := code_2010
  obtain ⟨_, h56⟩ := code_2656
  exact ⟨fun hH ↦ hH ▸ @placedBut_mask H _ _ _ hp _ h18 _ rfl, fun hH ↦ hH ▸ @placedBut_label H _ _ _ hp _ h9 _ h10, fun hH ↦ hH ▸ @placedBut_mask H _ _ _ hp _ h56 _ rfl⟩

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
  exact (@firstAt_iff H _ _ _ (fun a (e : a = @Host.addrOf H (cd + 2009)) ↦ by rw [e]; exact @label_noLib H _ _ _ hp _ h9 _ h10) hbase).2 r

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
  exact (@firstAt_iff H _ _ _ (fun a (e : a = @Host.addrOf H (cd + 2656)) ↦ by rw [e]; exact @instr_noLib H _ _ _ hp _ h56) hbase).2 r

end

/-! ## For the composition on one execution -/

/-- At each of the three cuts there is an instruction, at 2009 after its label. -/
theorem cut_sites : siteOk CpuProveExecution.code 1856 = true ∧ siteOk CpuProveExecution.code 2009 = true ∧ siteOk CpuProveExecution.code 2656 = true := by decide +kernel

/-- No cut is at an entry of the C library: an instruction of `prove_execution` stands there. -/
theorem cuts_noLib [Host] {k : Nat} (hp : Placed CpuProveExecution.code k) : ∀ n ∈ [1856, 2009, 2656], ∀ a, a = Host.addrOf (k + n) → ¬ Host.library.entry a := by
  obtain ⟨_, h1⟩ := code_1856
  obtain ⟨_, h2⟩ := code_2009
  obtain ⟨_, h3⟩ := code_2010
  obtain ⟨_, h4⟩ := code_2656
  rintro n hn a rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact instr_noLib hp h1
  · exact label_noLib hp h2 h3
  · exact instr_noLib hp h4

/-- The labels' addresses at the host with data at a cut. -/
theorem cut_inst [H : Host] {n : Nat} : @instLabelsOfHost (cutHost H n) = @instLabelsOfHost H := mask_inst

/-- A function with no label of `prove_execution` is placed at the host with data at a cut too. -/
theorem placed_cut [H : Host] {F : List Directive} {j k n : Nat} (hc : Placed CpuProveExecution.code k) (hs : siteOk CpuProveExecution.code n = true) (ha : apart F CpuProveExecution.code = true) (hp : Placed F j) : @Placed (cutHost H (k + n)) F j :=
  hp.mask fun q hq hz he ↦ off_site (offOk_mk ha hs (Nat.le_refl _)) hp hc ⟨q, hq, hz, Eq.symm he⟩

/-- On an execution from a state with `FirstAt`, the place where it ends. -/
theorem first_place_of [Host] {r : Nat → MachineState} {A : Int64} {P : MachineState → Prop} {i : Nat} {s : MachineState} (h : FirstAt (· = A) P s) (hr : Trace r) (hi : r i = s) : ∃ j, i ≤ j ∧ P (r j) ∧ ∀ l, i ≤ l → l < j → (r l).pc ≠ A := along_on h hr hi

/-- **Each of three cuts at the first place at its address**, one after the other from the place `i1`, or a stop `St` with no place before it at the next cut. `W`: the claim at the first; `V`: at the second, given the first; `E`: at the third. -/
@[expose] def FirstCuts (r : Nat → MachineState) (A1 A2 A3 : Int64) (St W : MachineState → Prop) (V E : MachineState → MachineState → Prop) (i1 : Nat) : Prop :=
  ∃ i2, i1 ≤ i2 ∧ (St (r i2) ∨ (r i2).pc = A1 ∧ W (r i2) ∧
    ∃ i3, i2 ≤ i3 ∧ (St (r i3) ∨ (r i3).pc = A2 ∧ V (r i2) (r i3) ∧
      ∃ i4, i3 ≤ i4 ∧ (St (r i4) ∨ (r i4).pc = A3 ∧ E (r i2) (r i4)) ∧
        ∀ l, i3 ≤ l → l < i4 → (r l).pc ≠ A3) ∧
      ∀ l, i2 ≤ l → l < i3 → (r l).pc ≠ A2) ∧
    ∀ l, i1 ≤ l → l < i2 → (r l).pc ≠ A1

/-- The three stretches, one after the other on one execution of the host's thread (`hbase`). `X`, `Y`: what the next stretch takes at the first and at the second cut. -/
theorem firstCuts_of [Host] {r : Nat → MachineState} {i1 : Nat} {A1 A2 A3 : Int64} {G St W X : MachineState → Prop} {V E E' Y : MachineState → MachineState → Prop} {s : MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hs : r i1 = s)
    (h1 : FirstAt (· = A1) (fun s ↦ X s ∨ G s) s) (h2 : ∀ s, s.data.fsBase = Host.tp → X s → FirstAt (· = A2) (fun e ↦ G e ∨ e.pc = A2 ∧ V s e ∧ Y s e) s) (h3 : ∀ s e, e.data.fsBase = Host.tp → Y s e → FirstAt (· = A3) (fun st ↦ G st ∨ st.pc = A3 ∧ E' s st) e)
    (stop : ∀ i, i1 ≤ i → G (r i) → St (r i)) (hX : ∀ s, X s → s.pc = A1 ∧ W s) (hE : ∀ s st, X s → st.pc = A3 → E' s st → E s st) : FirstCuts r A1 A2 A3 St W V E i1 := by
  obtain ⟨i2, p2, q2, n2⟩ := first_place_of h1 hr hs
  refine ⟨i2, p2, ?_, n2⟩
  rcases q2 with q2 | q2
  swap
  · exact .inl (stop _ p2 q2)
  obtain ⟨i3, p3, q3, n3⟩ := first_place_of (h2 _ ((hr.base _).trans hbase) q2) hr rfl
  refine .inr ⟨(hX _ q2).1, (hX _ q2).2, i3, p3, q3.imp (stop _ (Nat.le_trans p2 p3)) fun ⟨a1, a2, q3⟩ ↦ ⟨a1, a2, ?_⟩, n3⟩
  obtain ⟨i4, p4, q4, n4⟩ := first_place_of (h3 _ _ ((hr.base _).trans hbase) q3) hr rfl
  exact ⟨i4, p4, q4.imp (stop _ (Nat.le_trans p2 (Nat.le_trans p3 p4))) fun ⟨a1, a2⟩ ↦ ⟨a1, hE _ _ q2 a1 a2⟩, n4⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.placedBut_mask
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.site_first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.run_2009_first
