module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import Elf.X64.Sym.ReplaceLow
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvPut

/-!
# The merge's events in `segments::run` (x86-64): `Put`'s cell (`3120`, `3122`)

`putCell_step`: from the page's slot, the cell's tests and store. A written cell of another word goes to
`Mem::conflict`'s block (`3387`); else the word is stored, and a linked cell goes to `Mem::spread`'s block (`3146`),
the others to the next event's head. `cond_linked`, `cond_lane`: the tests.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event replay)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun (stateCode)
open ProverX64V3Clmul.Execute.SegWalk (WordE)

public section

section
variable [Host] {E0 : Env}

/-- **A lane's test.** -/
theorem cond_lane {a k : Sym} {x y : UInt64} {b : Bool} (ha : a.eval E0 = BitVec.ofNat 64 x.toNat)
    (hk : k.eval E0 = BitVec.ofNat 64 y.toNat) (h : (SBool.not (.cmp .eq .W64 a k)).eval E0 = b) :
    x = y ↔ b = false := by
  subst h
  show _ ↔ (!CmpOp.apply .eq .W64 (a.eval E0) (k.eval E0)) = false
  rw [ha, hk, eq64_apply, Bool.not_eq_false', decide_eq_true_iff]
  exact ⟨fun h ↦ by rw [h], fun h ↦ UInt64.toNat_inj.mp (ofNat64_inj x.toNat_lt y.toNat_lt h)⟩

/-- `sete`, then `cmp`: the flag merged into a register's low byte is tested as itself. -/
theorem cond_sete {x : Sym} {p : SBool} {b : Bool} (h : (SBool.not (.cmp .eq .W8
      (.bin .merge .W8 x (.ite p (.lit 1) (.lit 0))) (.lit 1))).eval E0 = b) : p.eval E0 = !b := by
  subst h
  have key : ∀ (y : BitVec 64) (c : BitVec 64), CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 y c) (BitVec.ofNat 64 1) =
      CmpOp.apply .eq .W8 c (BitVec.ofNat 64 1) := fun y c ↦ by
    show (BitVec.setWidth 8 (y.replaceLow (BitVec.setWidth 8 c)) == BitVec.setWidth 8 (BitVec.ofNat 64 1)) =
      (BitVec.setWidth 8 c == BitVec.setWidth 8 (BitVec.ofNat 64 1))
    rw [setWidth_replaceLow]
  show _ = !(!CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (x.eval E0) ((Sym.ite p (.lit 1) (.lit 0)).eval E0))
    (BitVec.ofNat 64 1))
  rw [key, Bool.not_not]
  simp only [Sym.eval]
  cases p.eval E0 <;> decide +kernel

/-- **`Written`'s test**, from the state's byte zero-extended. -/
theorem cond_written {x : Sym} {s : CellState} {b : Bool} (hx : x.eval E0 = BitVec.ofNat 64 (stateCode s))
    (h : (SBool.not (.cmp .eq .W8 (.un (.zext .W8) .W32 x) (.lit 2))).eval E0 = b) : s = .written ↔ b = false := by
  rw [cond_state (s' := .written) (b := !b) (zext8_state hx) rfl (by
    rw [← h]
    exact (Bool.not_not _).symm), Bool.not_eq_true']

/-- **`Written`'s test**, from the state's byte in memory. -/
theorem cond_written8 {x : Sym} {s : CellState} {b : Bool} (hx : x.eval E0 = BitVec.ofNat 64 (stateCode s))
    (h : (SBool.not (.cmp .eq .W8 x (.lit 2))).eval E0 = b) : s = .written ↔ b = false := by
  rw [cond_state (s' := .written) (b := !b) hx rfl (by
    rw [← h]
    exact (Bool.not_not _).symm), Bool.not_eq_true']

/-- **`Linked`'s test**, the flag merged into a register. -/
theorem cond_linked {x y : Sym} {s : CellState} {b : Bool} (hx : x.eval E0 = BitVec.ofNat 64 (stateCode s))
    (h : (SBool.not (.cmp .eq .W8 (.bin .merge .W8 y (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 x) (.lit 1)) (.lit 1)
      (.lit 0))) (.lit 1))).eval E0 = b) : s = .linked ↔ b = false := by
  rw [cond_state (s' := .linked) (zext8_state hx) rfl (cond_sete h), Bool.not_eq_true']

end

/-- A word whose lanes are the cell's is the cell's word. -/
theorem word_ext {x w : E} (h0 : x.c0.lane = w.c0.lane) (h1 : x.c1.lane = w.c1.lane) (h2 : x.c2.lane = w.c2.lane) :
    x = w :=
  LeanVM.Parameters.E.ext_c (LeanVM.Parameters.K.lane_injective h0) (LeanVM.Parameters.K.lane_injective h1)
    (LeanVM.Parameters.K.lane_injective h2)

/-- A word's 24 bytes agree. -/
theorem wordE_agree {d d' : DataMem} {x : BitVec 64} {w : E} (h : WordE d x w)
    (hag : ∀ k < 24, d'.get? (x + BitVec.ofNat 64 k) = d.get? (x + BitVec.ofNat 64 k)) : WordE d' x w := by
  refine ⟨WordAt.of_agree h.1 fun k hk ↦ hag k (by omega), WordAt.of_agree h.2.1 fun k hk ↦ ?_,
    WordAt.of_agree h.2.2 fun k hk ↦ ?_⟩
  · rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact hag _ (by omega)
  · rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact hag _ (by omega)

variable [Host] {F : EvFix} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64} {st : MachineState} {a : Nat}
  {v : Event}

/-- A frame word where the frame's bytes are as they were. -/
theorem wordE_frame {d d' : DataMem} {w : E} {o : Nat} (ho : o + 24 ≤ 2448)
    (h : WordE d (F.c.R + BitVec.ofNat 64 o) w)
    (hf : ∀ k < 2448, d'.get? (F.c.R + BitVec.ofNat 64 k) = d.get? (F.c.R + BitVec.ofNat 64 k)) :
    WordE d' (F.c.R + BitVec.ofNat 64 o) w := wordE_agree h fun k hk ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hf _ (by omega)

/-- **The word `w` of the frame at `o`** as a cut of the events reads it. -/
theorem EvM.frameWord [ObPin] {A : Cut2} {xb : List Region} (h : EvM F A xb l m mo g st)
    {rest : List (Nat × Nat)} (hrs : A.rs = Serial.baseRs ++ outR :: rest) {o : Nat} {w : E}
    (hw : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 o) w) :
    (Sym.load 0 (o + 8) 8).eval (A.envAt F.c.k g st.data) = BitVec.ofNat 64 w.c0.lane.toNat ∧
      (Sym.load 0 (o + 16) 8).eval (A.envAt F.c.k g st.data) = BitVec.ofNat 64 w.c1.lane.toNat ∧
      (Sym.load 0 (o + 24) 8).eval (A.envAt F.c.k g st.data) = BitVec.ofNat 64 w.c2.lane.toNat := by
  have h0 : (A.envAt F.c.k g st.data).base 0 = F.c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (A.regions g)[0]? = _ by rw [regions_of h.base hrs]; rfl)
  obtain ⟨w0, w1, w2⟩ := hw
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add] at w1
  rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add] at w2
  exact ⟨frame_loadK h0 w0, frame_loadK (o := o + 8) h0 w1, frame_loadK (o := o + 16) h0 w2⟩

/-- **`Put a w`'s cell**, from its page's slot: the next event with the word stored (`kL`); `Mem::spread`'s block, the
cell linked (`kS`); or `Mem::conflict`'s, the replay failing (`kC`). -/
theorem putCell_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c) {w : E}
    (h : EvM F (evPg 3120 .rax) [] (v :: l) m mo g st) (hlt : a < mo.used) (hput : EvPutOf F v m mo a w) (hg : PgAt a g)
    (hcx : reg st.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a))
    (hbx : reg st.data .rbx = BitVec.ofNat 64 a) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 448) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 704) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop}
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l (stored mo a w) g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      EvM F (evB 3146 3152) [] (v :: l) m (stored mo a w) g' st' → (mo.cells a).state = .linked →
      reg st'.data .rbx = BitVec.ofNat 64 a → WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 704) w →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvM F (evB 3387 3394) [] (v :: l) m mo g' st' →
      (mo.cells a).state = .written ∧ (mo.cells a).word ≠ w → EvAll F (fun sk ↦ replay sk m v = none) →
      reg st'.data .rbx = BitVec.ofNat 64 a → WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 448) w →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨rcx, rdx, -, rbx, -, r13, r14, hmem, hwr⟩ := wPg3120_f0
  refine h.page hp hL hlt hg hcx wPg3120 hwr hmem rdx rcx rfl wPg3120_0_3122.1 wPg3120_0_3122.2
    fun g2 st2 h2 _ hc hd hm2 ↦ ?_
  have hcur2 : EvCur F l.length st2.data := by
    unfold EvCur
    rw [show reg st2.data .r13 = reg st.data .r13 from hm2.regs .r13 _ r13]
    exact h.leaf_reg hL (rest := [(46, 8)]) rfl hm2 hwr r14 hcur
  have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 a := (hm2.regs .rbx _ rbx).trans hbx
  rw [← hd] at w1 w2
  have hrs2 : (evCl 3122 .rdx .rcx).rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  obtain ⟨-, hV⟩ := h2.cellVals hL hlt hc
  obtain ⟨f0, f1, f2⟩ := h2.frameWord hrs2 w1
  -- the tests
  have tW : ∀ {b : Bool}, _ → ((mo.cells a).state = .written ↔ b = false) := fun {b} hc ↦ cond_written (b := b) hV.s hc
  have tL : ∀ {b : Bool}, _ → ((mo.cells a).state = .linked ↔ b = false) := fun {b} hc ↦
    cond_linked (y := .bin .add .W64 (.reg .rdx) (.reg .rcx)) (b := b) hV.s hc
  have t0 : ∀ {b : Bool}, _ → ((mo.cells a).word.c0.lane = w.c0.lane ↔ b = false) := fun {b} hc ↦
    cond_lane (b := b) hV.c0 f0 hc
  have t1 : ∀ {b : Bool}, _ → ((mo.cells a).word.c1.lane = w.c1.lane ↔ b = false) := fun {b} hc ↦
    cond_lane (b := b) hV.c1 f1 hc
  have t2 : ∀ {b : Bool}, _ → ((mo.cells a).word.c2.lane = w.c2.lane ↔ b = false) := fun {b} hc ↦
    cond_lane (b := b) hV.c2 f2 hc
  -- a store
  obtain ⟨-, -, -, -, sbx, -, s13, s14, smem, -⟩ := wCl3122_f0
  have toS : ∀ {i r : Nat} {st3 : MachineState},
      Match ((evCl 3122 .rdx .rcx).envAt F.c.k g2 st2.data) wCl3122.S0 st3.data → st3.pc = Host.addrOf (F.c.k + i) →
      edgeOk2 [] (evCl 3122 .rdx .rcx) (evB i r) 14 wCl3122.S0 (Serial.writable ++ [(14, 0, 32)]) = true →
      ((evCl 3122 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3122 .rdx .rcx) (evB i r)) = true →
      EvM F (evB i r) [] (v :: l) m (stored mo a w) g2 st3 ∧ EvCur F l.length st3.data ∧
        WordE st3.data.dmem (F.c.R + BitVec.ofNat 64 704) w := fun {i r st3} hm3 hpc3 hok hcov ↦ by
    obtain ⟨h3, hfr, ho⟩ := h2.store hL hK hlt hc w1 (b := true) (fun e ↦ by cases e) hm3 smem (by decide) hpc3 hok hcov
    refine ⟨h3, ?_, wordE_frame (by decide) w2 hfr⟩
    unfold EvCur
    rw [show reg st3.data .r13 = reg st2.data .r13 from hm3.regs .r13 _ s13]
    exact hcur2.keep h2 rfl h3.out (fun l hl ↦ ho l (by rwa [List.append_nil] at hl)) (hm3.regs .r14 _ s14)
  have toL : ∀ {st3 : MachineState},
      Match ((evCl 3122 .rdx .rcx).envAt F.c.k g2 st2.data) wCl3122.S0 st3.data → st3.pc = Host.addrOf (F.c.k + 3064) →
      ¬((mo.cells a).state = .written ∧ (mo.cells a).word ≠ w) → (mo.cells a).state ≠ .linked →
      Eventually (step1 Host.exe) R st3 := fun hm3 hpc3 hn hl ↦ by
    obtain ⟨h3, hcur3, -⟩ := toS (r := 0) hm3 hpc3 wCl3122_0_3064.1 wCl3122_0_3064.2
    exact kL _ _ (h3.step fun s' gs w' gj a1 a2 ↦
      (hput s' gs w' gj a1 a2).trans (put_plain hn hl)) hcur3
  have toSp : ∀ {st3 : MachineState},
      Match ((evCl 3122 .rdx .rcx).envAt F.c.k g2 st2.data) wCl3122.S0 st3.data → st3.pc = Host.addrOf (F.c.k + 3146) →
      (mo.cells a).state = .linked → Eventually (step1 Host.exe) R st3 := fun hm3 hpc3 hl ↦ by
    obtain ⟨h3, hcur3, hw3⟩ := toS hm3 hpc3 wCl3122_0_3146.1 wCl3122_0_3146.2
    exact kS _ _ h3 hl ((hm3.regs .rbx _ sbx).trans hbx2) hw3 hcur3
  -- a conflict
  have toC : ∀ {S : SState} {st3 : MachineState}, Match ((evCl 3122 .rdx .rcx).envAt F.c.k g2 st2.data) S st3.data →
      S.mem = [] → writesWithin S scrLim = true → S.reg .rbx = some (.reg .rbx) → S.reg .r13 = some (.reg .r13) →
      S.reg .r14 = some (.reg .r14) → st3.pc = Host.addrOf (F.c.k + 3387) →
      edgeOk2 [] (evCl 3122 .rdx .rcx) (evB 3387 3394) 14 S Serial.writable = true →
      (mo.cells a).state = .written → (mo.cells a).word ≠ w → Eventually (step1 Host.exe) R st3 :=
    fun hm3 hmem3 hw3 e1 e2 e3 hpc3 hok hst hne ↦ by
    refine kC _ _ (h2.toBlock hL hrs2 hm3 hw3 hpc3 hok wCl3122_1_3387.2) ⟨hst, hne⟩ (fun s' gs w' gj a1 a2 ↦
      (hput s' gs w' gj a1 a2).trans (put_conflict hst hne)) ((hm3.regs .rbx _ e1).trans hbx2) ?_ ?_
    · rw [hm3.dmem_eq_ro h2.at2.wf hmem3]
      exact w1
    · unfold EvCur
      rw [show reg _ .r13 = reg st2.data .r13 from hm3.regs .r13 _ e2]
      exact h2.leaf_reg hL hrs2 hm3 hw3 e3 hcur2
  refine At2.walkB hp h2.at2 wCl3122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
  · exact toL hm3 hpc3 (fun e ↦ absurd ((tW hc3.2.1).mp e.1) (by decide)) fun e ↦ absurd ((tL hc3.1).mp e) (by decide)
  · exact toSp hm3 hpc3 ((tL hc3.1).mpr rfl)
  · obtain ⟨-, -, -, -, e1, -, e2, e3, e4, e5⟩ := wCl3122_f1
    exact toC hm3 e4 e5 e1 e2 e3 hpc3 wCl3122_1_3387.1 ((tW hc3.2.1).mpr rfl)
      fun e ↦ absurd ((t0 hc3.1).mp (by rw [e])) (by decide)
  · obtain ⟨-, -, -, -, e1, -, e2, e3, e4, e5⟩ := wCl3122_f2
    exact toC hm3 e4 e5 e1 e2 e3 hpc3 wCl3122_2_3387.1 ((tW hc3.2.2.1).mpr rfl)
      fun e ↦ absurd ((t1 hc3.1).mp (by rw [e])) (by decide)
  · obtain ⟨-, -, -, -, e1, -, e2, e3, e4, e5⟩ := wCl3122_f3
    exact toC hm3 e4 e5 e1 e2 e3 hpc3 wCl3122_3_3387.1 ((tW hc3.2.2.2.1).mpr rfl)
      fun e ↦ absurd ((t2 hc3.1).mp (by rw [e])) (by decide)
  · exact toL hm3 hpc3
      (fun e ↦ e.2 (word_ext ((t0 hc3.2.2.2.1).mpr rfl) ((t1 hc3.2.2.1).mpr rfl) ((t2 hc3.2.1).mpr rfl)))
      fun e ↦ absurd ((tL hc3.1).mp e) (by decide)
  · exact absurd (((tL hc3.1).mpr rfl).symm.trans ((tW hc3.2.2.2.2.1).mpr rfl)) (by decide)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
