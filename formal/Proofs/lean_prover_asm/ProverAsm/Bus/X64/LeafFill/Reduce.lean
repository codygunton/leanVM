module

public import ProverAsm.Bus.X64.LeafFill.Turn

/-!
# `LeafBlock::fill`: the reduction of a turn

- `le_step`: the sums reduced, the constant added (and the slots' old content, when the block adds), the four slots written and the powers
  stepped by `g^4`.
- `lanes_loop`: all the turns, to the release of the buffer with the model's `fillLanes` in the output.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem end_iff {a : BitVec 64} {u v : Nat} (h0 : 0 < u) (h1 : u ≤ v) (h2 : a.toNat + v ≤ 2 ^ 64) :
    (a + BitVec.ofNat 64 u).toNat = (a + BitVec.ofNat 64 v).toNat ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  omega

/-- **The step that writes the four slots**: the output after the turn; the coefficients and the inputs as they were. -/
theorem le_writes (hx : Ok x) {s : Nat} (hA : At k x bf le (LeQ x bf s) g st) {S : SState} {st' : MachineState}
    (hm : Match (le.envAt k g st.data) S st'.data) (hw : writesWithin S [(0, 0, 320), (8, 0, 96)] = true) (hok : outOk S x.lb.onto = true) :
    SlotsAt st'.data.dmem x.op (x.lanesA (s + 1)).1 ∧ (∀ g', BufG x bf g' → g' 38 = g 38 → Coef x st'.data.dmem (g' 38) x.T) ∧
      (∀ a, x.inputs a → st'.data.dmem.get? a = x.m0.dmem.get? a) ∧
      ∀ a, InLim (le.envAt k g st.data) [(8, 0, 96)] a → x.OutB a := by
  obtain ⟨-, hL, hS⟩ := hA.p
  have hro := hL.rows hx
  have hsz := lanesA_size (x := x) s
  have hsame := leaf_same hA hm hw (by decide)
  have hr8 : (le.envAt k g st.data).regions[8]? = some (x.op + BitVec.ofNat 64 (96 * s), 96) := by
    rw [env_reg (A := le) (r := 8) (j := 46) (n := 96) rfl, hL.g46]
  have hout := inK_out hx (o := 96 * s) (len := 96) (by omega) (by decide)
  have hlim : ∀ a, InLim (le.envAt k g st.data) [(8, 0, 96)] a → InRange (x.op + BitVec.ofNat 64 (96 * s)) 96 a := fun a ha ↦ lim_in hr8 hout.1 ha
  have hW : ∀ a, (KB x .frm a ∨ InLim (le.envAt k g st.data) [(8, 0, 96)] a) → KB x .frm a ∨ x.OutB a := fun a ha ↦
    ha.imp_right fun h ↦ out_of_range hout (hlim a h)
  refine ⟨?_, fun g' hb h38 ↦ coef_move hx hA hb hsame hW (by rw [h38]; exact hL.coef), fun a ha ↦ ?_, fun a h ↦ out_of_range hout (hlim a h)⟩
  · obtain ⟨hz1, hz2⟩ := lanesA_slot (x := x) s
    refine slots_step (b := 4 * s) (m := 4) hL.sl (hm.kept_ro hA.wf) hsame hz1 (by omega) (fun q hq hr ↦ ?_) (fun p hp ↦ ?_) fun l hl v hv ↦ ?_
    · rcases hq with hq | hq
      · exact (kb_disj hx (k1 := .frm) (k2 := .out) (by decide) hq (by show InRange _ _ _; rw [← hsz]; exact hr)).elim
      · rw [show 24 * (4 * s) = 96 * s by omega]; exact hlim q hq
    · rw [hz2, ite_eq_right hp]
    · rw [hz2, ite_eq_left (by omega)] at hv
      have hlt : 4 * s + l < (x.lanesA s).1.size := by omega
      rw [Array.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hv
      have := slot_leaf (o := 24 * l) (v := v) hm hr8 (by omega) hout.1 fun c hc ↦ ?_
      · rw [add_ofNat, show 96 * s + 24 * l = 24 * (4 * s + l) by omega] at this
        exact this
      · have h1 := List.all_eq_true.mp (List.all_eq_true.mp hok l (List.mem_range.mpr hl)) c (List.mem_range.mpr hc)
        split at h1
        case h_2 => cases h1
        case h_1 w hwd =>
        refine ⟨w, hwd, ?_⟩
        rw [red_eval h1 (nib4_eval hl (by simp [List.getElem?_map, List.getElem?_range hl]))]
        show _ ^^^ red (g (acL c l)) (g (acL c l + 1)) = _
        rw [hS l hl c hc]
        have hk : g (71 + c) = lm x.lb.constPart c := by
          interval_cases c
          · exact hL.kg.1
          · exact hL.kg.2.1
          · exact hL.kg.2.2.1
        unfold ProverAsm.Model.Bus.Leaves.LeafBlock.laneSlot at hv
        rw [show x.z0 + (4 * s + l) = x.z0 + 4 * s + l by omega] at hv
        by_cases ho : x.lb.onto = true
        · rw [ite_eq_left ho] at hv ⊢
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hv
          have hold := hL.sl.2.2 (4 * s + l) hlt u hu
          have hld : (Sym.load 8 (24 * l + 8 * c) 8).eval (le.envAt k g st.data) = lm u c := by
            refine load_lm (o' := 24 * l) hr8 rfl hc ?_ ?_
            · rw [add_ofNat]; exact (inK_out hx (o := 96 * s + 24 * l) (len := 24) (by omega) (by decide)).1
            · rw [add_ofNat, show 96 * s + 24 * l = 24 * (4 * s + l) by omega]; exact hold
          show (g (71 + c) ^^^ ((Sym.load 8 (24 * l + 8 * c) 8).eval _ ^^^ 0#64)) ^^^ _ = _
          rw [hld, hk, lm_add, lm_add, BitVec.xor_zero]
          ac_rfl
        · rw [ite_eq_right ho] at hv ⊢
          obtain rfl := Option.some.inj hv
          show (g (71 + c) ^^^ 0#64) ^^^ _ = _
          rw [hk, lm_add, BitVec.xor_zero, BitVec.xor_comm]
  · have hi := hx.inp a ha
    rw [hsame a fun hw ↦ ?_]
    · exact hL.inp a ha
    · rcases hW a hw with hw | hw
      · exact kb_disj hx (k1 := .frm) (k2 := .rd) (by decide) hw (.inl ha)
      · exact hi.2.2.2 hw

/-- **The reduction**, then the next turn or the release. -/
theorem le_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {s : Nat} (hA : At k x bf le (LeQ x bf s) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf fr (fun g d ↦ LnQ x g d ∧ BufG x bf g) g' st' ∨ At k x bf lq (LG x bf (s + 1)) g' st') st := by
  obtain ⟨-, hL, hS⟩ := hA.p
  have hro := hL.rows hx
  have hlt := hL.lt
  have hb8 : (le.envAt k g st.data).base 8 = x.op + BitVec.ofNat 64 (96 * s) := by
    rw [env_base (A := le) (r := 8) (j := 46) (n := 96) rfl, hL.g46]
  have hopn : x.op.toNat + 24 * x.N ≤ 2 ^ 64 := hx.slots.1
  have hN := lanesA_size (x := x) s
  have h46 : (Sym.ptr 8 96).eval (le.envAt k g st.data) = x.op + BitVec.ofNat 64 (96 * (s + 1)) := by
    show (le.envAt k g st.data).base 8 + BitVec.ofNat 64 96 = _
    rw [hb8, add_ofNat]; rfl
  have hend : (SBool.cmp .eq .W64 (.ptr 8 96) (.var 45)).eval (le.envAt k g st.data) = decide (s + 1 = x.n / 4) := by
    show CmpOp.apply .eq .W64 ((Sym.ptr 8 96).eval (le.envAt k g st.data)) (g 45) = _
    rw [h46, hL.g45, eq64]
    have h1 : 0 < 96 * (s + 1) := by omega
    have h2 : 96 * (s + 1) ≤ 96 * (x.n / 4) := by omega
    have h3 : x.op.toNat + 96 * (x.n / 4) ≤ 2 ^ 64 := by omega
    congr 1
    rw [end_iff h1 h2 h3]
    exact propext ⟨fun h ↦ by omega, fun h ↦ by rw [h]⟩
  have hfl : (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 48)) (.lit 0)).eval (le.envAt k g st.data) = !x.lb.onto := by
    show CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (g 48)) (BitVec.ofNat 64 0) = _
    rw [hL.g48]
    cases x.lb.onto <;> rfl
  have next : ∀ {S : SState} {st' : MachineState}, Match (le.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + lq.i) →
      eOk (sLeQ S) le lq [.out] 8 [] S [(8, 0, 96)] = true → outOk S x.lb.onto = true →
      prodOk S .mm4 (fun j ↦ .var (74 + j)) (fun _ ↦ .var 70) = true → s + 1 ≠ x.n / 4 →
      ∃ g', At k x bf lq (LG x bf (s + 1)) g' st' := fun {S st'} hm hpc hok ho hpr hne ↦ by
    obtain ⟨hsl, hco, hin, hou⟩ := le_writes hx hA hm (eOk_parts hok).1 ho
    have hg : ∀ j, j < 46 ∨ 48 ≤ j ∧ j < 74 → gOf (sLeQ S) (le.envAt k g st.data) j = g j := fun j hj ↦ gOf_none fun q hq he ↦ by
      simp only [sLeQ, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at he <;> omega
    have hB : BufG x bf (gOf (sLeQ S) (le.envAt k g st.data)) := by
      have hB := hL.buf
      cases bf with
      | none => exact hB
      | some p => exact hB
    have h46' : gOf (sLeQ S) (le.envAt k g st.data) 46 = x.op + BitVec.ofNat 64 (96 * (s + 1)) := h46
    refine ⟨_, edge (B := lq) (Q' := LG x bf (s + 1)) hx hA hm hpc hok (fun a h ↦ .inl (hou a h))
      (inK_slot (o := 96 * (s + 1)) (len := 96) hx rfl h46' (by omega) (by decide)) (fun r h1 h2 ↦ (out_kind h1 h2).elim) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) ⟨(hg 4 (by decide)).trans hL.g4, (hg 8 (by decide)).trans hL.g8, (hg 9 (by decide)).trans hL.g9, (hg 30 (by decide)).trans hL.g30,
        hL.tm, hL.kg, hB, hco _ hB rfl, hin, (hg 45 (by decide)).trans hL.g45, (hg 48 (by decide)).trans hL.g48, (hg 70 (by decide)).trans hL.g70,
        h46', ?_, fun l hl ↦ ?_, by omega, hsl⟩⟩
    · show BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1) = _
      rw [hL.g47, add64, ← BitVec.ofNat_add]
    · have e : gOf (sLeQ S) (le.envAt k g st.data) (74 + l) = (laneOf S .mm4 l).eval (le.envAt k g st.data) := by interval_cases l <;> rfl
      have hr := List.all_eq_true.mp hpr l (List.mem_range.mpr hl)
      rw [e, red_eval hr (nib4_eval hl (by simp [List.getElem?_map, List.getElem?_range hl])), lo64_eval, hi64_eval]
      show 0#64 ^^^ rp (g (74 + l)) (g 70) = _
      rw [hL.pw l hl, hL.g70, rp_gWord, show x.z0 + 4 * s + l + 4 = x.z0 + 4 * (s + 1) + l by omega]
      exact BitVec.zero_xor
  have done : ∀ {S : SState} {st' : MachineState}, Match (le.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + fr.i) →
      eOk [] le fr [] 8 [] S [(8, 0, 96)] = true → outOk S x.lb.onto = true → s + 1 = x.n / 4 →
      ∃ g', At k x bf fr (fun g d ↦ LnQ x g d ∧ BufG x bf g) g' st' := fun {S st'} hm hpc hok ho he ↦ by
    obtain ⟨hsl, -, -, hou⟩ := le_writes hx hA hm (eOk_parts hok).1 ho
    refine ⟨gOf [] (le.envAt k g st.data), edge (B := fr) hx hA hm hpc hok (fun a h ↦ .inl (hou a h)) (flat_reg rfl) (fun r hr _ ↦ flat_reg₂ rfl r hr)
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) ⟨⟨hL.g4.trans ?_, hL.g30, hL.tm, hL.kg, ?_⟩, hL.buf⟩⟩
    · exact BitVec.eq_of_toNat_eq (by rw [hx.z0, nat64 (by have := hx.z0lt; omega)])
    · rw [lanes_eq, ← he]; exact hsl
  refine hA.walk hr hp hx wLe ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h0 := hend.symm.trans (holds_cond h (b := true) (by decide +kernel))
    have h1 := hfl.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at h0
    have h1' : x.lb.onto = false := by simpa using h1
    obtain ⟨g', h'⟩ := done h.1 h.2.2 eLeFn (by rw [h1']; exact vLeN') h0
    exact .done _ ⟨g', .inl h'⟩
  · have h0 := hend.symm.trans (holds_cond h (b := false) (by decide +kernel))
    have h1 := hfl.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h0
    have h1' : x.lb.onto = false := by simpa using h1
    obtain ⟨g', h'⟩ := next h.1 h.2.2 eLeQn (by rw [h1']; exact vLeN') vLeN h0
    exact .done _ ⟨g', .inr h'⟩
  · have h0 := hend.symm.trans (holds_cond h (b := true) (by decide +kernel))
    have h1 := hfl.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_true_eq] at h0
    have h1' : x.lb.onto = true := by simpa using h1
    obtain ⟨g', h'⟩ := done h.1 h.2.2 eLeFo (by rw [h1']; exact vLeO') h0
    exact .done _ ⟨g', .inl h'⟩
  · have h0 := hend.symm.trans (holds_cond h (b := false) (by decide +kernel))
    have h1 := hfl.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h0
    have h1' : x.lb.onto = true := by simpa using h1
    obtain ⟨g', h'⟩ := next h.1 h.2.2 eLeQo (by rw [h1']; exact vLeO') vLeO h0
    exact .done _ ⟨g', .inr h'⟩

/-- **All the turns.** -/
theorem lanes_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {n : Nat} : ∀ {s : Nat} {g : Nat → BitVec 64} {st : MachineState}, x.n / 4 - s = n →
    At k x bf lq (LG x bf s) g st →
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf fr (fun g d ↦ LnQ x g d ∧ BufG x bf g) g' st') st := by
  induction n with
  | zero => intro s g st hn hA; have := hA.p.2.lt; omega
  | succ n ih =>
    intro s g st hn hA
    refine (lq_step hr hp hx hA).bindR fun st1 ⟨g1, h1⟩ ↦ (le_step hr hp hx h1).bindR fun st2 ⟨g2, h2⟩ ↦ ?_
    rcases h2 with h2 | h2
    · exact .done _ ⟨g2, h2⟩
    · exact ih (by omega) h2

end

end

end ProverAsm.Bus.X64.LeafFill
