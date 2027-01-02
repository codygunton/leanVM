module

public import ProverAsm.Verifier.X64.WeightsOf.Bit
import ProverX64V3Clmul.Hints.Words
import ProverAsm.Heavy

/-!
# `verifier::keccak::weights_of` meets its contract

`weightsSpec`: rustc's `weights_of` meets `WeightsSpec`, `malloc` meeting its own contract.
-/

namespace ProverAsm.Verifier.X64.WeightsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Bus.X64.Sret
open ProverAsm.Bus.X64
open ProverX64V3Clmul.Verifier.KeccakWeightsOf (code)

set_option Elab.async false

@[expose] public section

/-- The word `wr` of a label region, as the region's constant has it. -/
def labOk (wr : Write) : Bool :=
  match wr.v with
  | .lit v => wr.n == 8 && decide (3 ≤ wr.r) && decide (wr.r < 13) && match weightsTables[wr.r - 3]? with
    | some t => (labs[wr.r - 2]?).map (·.1) == some t.1 && (List.range 8).all fun i ↦ t.2[wr.off + i]? == some (Sym.byteOf (BitVec.ofNat 64 v) i)
    | none => false
  | _ => decide (wr = ⟨2, 0, 8, .label "malloc"⟩)

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc Sf : Nat} {σ0 : RtState} {T : BitVec 64} {f : Label} {wins : Nat → List Window} {N : Nat} {words : List E} {len : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState} {w i z : Nat}

omit [Host] in
theorem labW_ok : labW.all labOk = true := by decide +kernel

/-- **At the entry.** -/
theorem at_entry (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) :
    AtS k rt S fsz 24 σ0 m0 entry (fun _ ↦ []) (fun _ _ ↦ True) (entryG m0 fsz labs) ⟨m0, Host.addrOf k⟩ := by
  have t : Tgt k S 24 σ0 m0 entry (entryG m0 fsz labs) [] (fun _ _ ↦ True) m0 := tgt_of C (rs := []) (ro := []) (born := []) (by decide +kernel) rfl rfl rfl bases_entry (entryG_low (by decide))
    I.aligned (fun _ h ↦ nomatch h) (fun _ _ h ↦ by simp at h) (fun _ h ↦ nomatch h) trivial
  refine Ctx.atS (rest := []) (labs := labs) (lw := labW) (ret := 17) (rs := roL) (bd := alignW) C t.regs (fun wr hw i hi ↦ ?_) t.bd rfl trivial
  have hbase : ∀ {j : Nat} (hj : j < labs.length), ((Cut2.entry fsz [(5, 24)] labs labW 17 roL alignW).envAt k (entryG m0 fsz labs) m0).base (2 + j) = (Kraken.Labels.label! labs[j].1).toBitVec :=
    fun hj ↦ entry_label_base (rest := [(5, 24)]) hj
  have hok := List.all_eq_true.mp labW_ok wr hw
  obtain ⟨r, o, n, v⟩ := wr
  unfold labOk at hok
  simp only at hok hi ⊢
  split at hok
  · rename_i v'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨rfl, h3⟩, h13⟩, hok⟩ := hok
    split at hok
    · rename_i t ht
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
      obtain ⟨hl, hby⟩ := hok
      have hj : r - 2 < labs.length := by rw [show labs.length = 11 by decide]; omega
      have hb := hbase hj
      rw [show 2 + (r - 2) = r by omega] at hb
      rw [List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hl
      rw [hb, hl]
      have hbt := hby i hi
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hbt
      have := I.tables t (List.mem_of_getElem? ht) (o + i) hlt
      rw [he] at this
      exact this
    · cases hok
  · have e := of_decide_eq_true hok
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Write.mk.inj e
    rw [hbase (j := 0) (by decide), Nat.zero_add]
    have h := ProverX64V3Clmul.Hints.get?_of_wordAt (C.rtPre.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).1 hi
    refine h.trans ?_
    show some _ = some (Sym.byteOf (Kraken.label! "malloc").toBitVec i)
    rw [Sym.byteOf, Nat.pow_mul]

/-- Where a run ends: the return, or the stop of a failed allocation. -/
abbrev Fin' (rt : Runtime) (S : Nat) (σ0 : RtState) (wins : Nat → List Window) (words : List E) (len : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ WeightsPost rt S σ0 wins words len m0 st.data) ∨ AllocStop st

section
variable (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
include hp C I

/-- **The bits of a window**, from the bit `z`. -/
theorem bit_run : ∀ (n : Nat) {z : Nat} {g : Nat → BitVec 64} {st : MachineState}, (wn wins w i).len - z ≤ n →
    AtS k rt S fsz 24 σ0 m0 bh (blk len) (PB wins words len T (reg m0 .rdx) w i z) g st → Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', AtS k rt S fsz 24 σ0 m0 nx (blk len) (PN wins words len (reg m0 .rdx) w) g' st') ∨
      ∃ g', AtS k rt S fsz 24 σ0 m0 wh (blk len) (PW wins words len T (reg m0 .rdx) w (i + 1)) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro z g st hn hA
    obtain ⟨σ, -, -, -, -, -, hz, -⟩ := id hA.p
    omega
  | succ n ih =>
    intro z g st hn hA
    refine Eventually.bind (bh_step hp C I hA) fun _ ⟨_, h⟩ ↦ Eventually.bind (mt_step hp C I h) fun _ ⟨_, h⟩ ↦ ?_
    refine Eventually.bind (rt_step hp C I h) fun _ ⟨_, h⟩ ↦ Eventually.bind (md_step hp C I h) fun _ ⟨_, h⟩ ↦ ?_
    refine Eventually.bind (sb_step hp C I h) fun _ ⟨_, h⟩ ↦ Eventually.bind (rd_step hp C I h) fun _ h ↦ ?_
    rcases h with ⟨g', h, hz⟩ | h
    · exact ih (by omega) h
    · exact .done _ h

/-- **The windows of a word**, from the window `i`. -/
theorem win_run : ∀ (n : Nat) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}, (wins w).length - i ≤ n →
    AtS k rt S fsz 24 σ0 m0 wh (blk len) (PW wins words len T (reg m0 .rdx) w i) g st → Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', AtS k rt S fsz 24 σ0 m0 nx (blk len) (PN wins words len (reg m0 .rdx) w) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro i g st hn hA
    obtain ⟨σ, -, -, -, hi, -⟩ := id hA.p
    omega
  | succ n ih =>
    intro i g st hn hA
    have hi : i < (wins w).length := by obtain ⟨σ, -, -, -, hi, -⟩ := id hA.p; exact hi
    refine Eventually.bind (wh_step hp C I hA) fun _ h ↦ ?_
    rcases h with ⟨_, h⟩ | h | ⟨_, h⟩
    · refine Eventually.bind (bit_run hp C I _ le_rfl h) fun _ h ↦ ?_
      rcases h with h | ⟨_, h⟩
      · exact .done _ h
      · exact ih (by omega) h
    · exact .done _ h
    · exact ih (by omega) h

/-- **The words**, from the word `w`. -/
theorem word_run (hfn : WindowFnSpec Sf T wins N f) (hSf : Sf + fsz ≤ S) : ∀ (n : Nat) {w : Nat} {g : Nat → BitVec 64} {st : MachineState}, words.length - w ≤ n →
    AtS k rt S fsz 24 σ0 m0 hd (blk len) (PO wins words len (reg m0 .rdx) w) g st → Eventually (step1 Host.exe) (Fin' rt S σ0 wins words len m0) st := by
  intro n
  induction n with
  | zero =>
    intro w g st hn hA
    obtain ⟨σ, -, -, ⟨hw, -⟩, -⟩ := id hA.p
    omega
  | succ n ih =>
    intro w g st hn hA
    have hw : w < words.length := by obtain ⟨σ, -, -, ⟨hw, -⟩, -⟩ := id hA.p; exact hw
    have next : ∀ {g : Nat → BitVec 64} {st : MachineState}, AtS k rt S fsz 24 σ0 m0 nx (blk len) (PN wins words len (reg m0 .rdx) w) g st →
        Eventually (step1 Host.exe) (Fin' rt S σ0 wins words len m0) st := fun h ↦ Eventually.bind (nx_step hp C I h) fun _ h ↦ by
      rcases h with ⟨_, h⟩ | h
      · exact ih (by omega) h
      · exact .done _ (.inl h)
    refine Eventually.bind (hd_step hp hfn hSf C I hA) fun _ ⟨_, h⟩ ↦ Eventually.bind (ac_step hp C I h) fun _ h ↦ ?_
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact next h
    · exact Eventually.bind (rv_step hp C I h) fun _ ⟨_, h⟩ ↦ Eventually.bind (win_run hp C I _ le_rfl h) fun _ ⟨_, h⟩ ↦ next h

/-- **The last eight zeros**, one at a time. -/
theorem z1_run : ∀ (n : Nat) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}, 7 - j ≤ n →
    AtS k rt S fsz 24 σ0 m0 z1 (blk len) (PZ1 len j) g st → Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 tl (blk len) (PZ (len - 1)) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro j g st hn hA
    obtain ⟨σ, -, -, -, hj, -⟩ := id hA.p
    omega
  | succ n ih =>
    intro j g st hn hA
    have hj : j < 7 := by obtain ⟨σ, -, -, -, hj, -⟩ := id hA.p; exact hj
    refine Eventually.bind (z1_step hp C I hA) fun _ h ↦ ?_
    rcases h with ⟨_, h⟩ | h
    · exact ih (by omega) h
    · exact .done _ h

/-- **The zeros**, eight at a time. -/
theorem z8_run : ∀ (n : Nat) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}, len - i ≤ n →
    AtS k rt S fsz 24 σ0 m0 z8 (blk len) (PZ8 len i) g st → Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 z1 (blk len) (PZ1 len 0) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro i g st hn hA
    obtain ⟨σ, -, -, -, -, hi, -⟩ := id hA.p
    omega
  | succ n ih =>
    intro i g st hn hA
    refine Eventually.bind (z8_step hp C I hA) fun _ h ↦ ?_
    rcases h with ⟨_, h, hi⟩ | h
    · exact ih (by omega) h
    · exact .done _ h

end

/-- **`weights_of` meets its contract**, `malloc` meeting its own for `Sc` bytes of stack. -/
theorem weightsSpec (hp : Placed code k) (hmal : MallocSpec rt Sc) (hSc : Sc + fsz ≤ S) (hSf : Sf + fsz ≤ S) : WeightsSpec rt S Sf := by
  intro σ0 T f wins N words len hfn m0 hpre
  have hS : fsz ≤ S := by omega
  have C := ctx_of hS hpre
  have I := inp_of hpre
  have hl : Kraken.label! weightsOfLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.mono (p := Fin' rt S σ0 wins words len m0) ?_ fun _ h ↦ h.imp_right fun h ↦ ⟨h.atStop, h⟩
  refine Eventually.bind (entry_step hp hmal hSc C I (at_entry C I)) fun _ ⟨_, h⟩ ↦ Eventually.bind (pm_step hp C I h) fun _ h ↦ ?_
  rcases h with h | ⟨_, h⟩
  · exact .done _ (.inr h)
  · exact Eventually.bind (z8_run hp C I _ le_rfl h) fun _ ⟨_, h⟩ ↦ Eventually.bind (z1_run hp C I _ le_rfl h) fun _ ⟨_, h⟩ ↦
      Eventually.bind (tl_step hp C I h) fun _ ⟨_, h⟩ ↦ word_run hp C I hfn hSf _ le_rfl h

end

#guard_axioms weightsSpec

end ProverAsm.Verifier.X64.WeightsOf
