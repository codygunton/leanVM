module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCells

/-!
# The merge's events in `segments::run` (x86-64): a link's store

A link's store of one cell's word to the other, from its page's slot: `putB_step` (`3269`, the second cell), `putA_step`
(`3334`, the first). A written cell of another word goes to `Mem::conflict`'s block (`3284`, `3412`), a linked one,
stored, to `Mem::spread`'s (`3366`, `3460`), the others, stored, to the event's join (`3383`), RAX `-1`: no error.
`EvM.putKit`: the three ways, for both sites.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event replay)
open ProverX64V3Clmul.Execute.Ends (writesWords)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegWalk (WordE)

@[expose] public section

/-- `-1` in RAX: the event's step has no error. -/
def okRax : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- **Cell `x` of `m` conflicts with a store of `w`**: written, of another word. -/
def EvConf (m : Mem GPow) (x : Nat) (w : E) : Prop := (m.cells x).state = .written ∧ (m.cells x).word ≠ w

end

public section

variable [Host] {F : EvFix} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64} {st : MachineState} {v : Event}
  {x : Nat} {w : E}

/-- **The ways of a link's store**, from the cell's cut `i`: to the join, to `Mem::spread`'s block, to
`Mem::conflict`'s. -/
theorem EvM.putKit [ObPin] (hL : Layout F.c) (hK : KitImage F.c) {i : Nat} (h : EvM F (evCl i .rdx .rcx) [] (v :: l) m mo g st)
    (hput : EvPutOf F v m mo x w) (hlt : x < mo.used) (hc : ClAt x g st.data.dmem) {X : Reg64}
    (hx : reg st.data X = BitVec.ofNat 64 x) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 528) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 800) w) (hcur : EvCur F l.length st.data) :
    (∀ {S : SState} {st' : MachineState} {b : Bool}, Match ((evCl i .rdx .rcx).envAt F.c.k g st.data) S st'.data →
      S.mem = storeMem 528 b → writesWords (storeMem 528 b) (wsOf (storeMem 528 b)) = true →
      (b = false → (mo.cells x).state = .written) →
      S.reg .rax = some (.lit 18446744073709551615) → S.reg .r13 = some (.reg .r13) → S.reg .r14 = some (.reg .r14) →
      st'.pc = Host.addrOf (F.c.k + 3383) →
      edgeOk2 [] (evCl i .rdx .rcx) (evJ 3383) 14 S (Serial.writable ++ [(14, 0, 32)]) = true →
      ((evCl i .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl i .rdx .rcx) (evJ 3383)) = true →
      ¬ EvConf mo x w → (mo.cells x).state ≠ .linked →
      EvS F (evJ 3383) l (stored mo x w) g st' ∧ reg st'.data .rax = okRax ∧ EvCur F l.length st'.data) ∧
    (∀ {S : SState} {st' : MachineState} {i' r : Nat}, Match ((evCl i .rdx .rcx).envAt F.c.k g st.data) S st'.data →
      S.mem = storeMem 528 true → S.reg X = some (.reg X) → S.reg .r13 = some (.reg .r13) →
      S.reg .r14 = some (.reg .r14) → st'.pc = Host.addrOf (F.c.k + i') →
      edgeOk2 [] (evCl i .rdx .rcx) (evB i' r) 14 S (Serial.writable ++ [(14, 0, 32)]) = true →
      ((evCl i .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl i .rdx .rcx) (evB i' r)) = true →
      EvM F (evB i' r) [] (v :: l) m (stored mo x w) g st' ∧ reg st'.data X = BitVec.ofNat 64 x ∧
        WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) w ∧ EvCur F l.length st'.data) ∧
    (∀ {S : SState} {st' : MachineState} {i' r : Nat}, Match ((evCl i .rdx .rcx).envAt F.c.k g st.data) S st'.data →
      S.mem = [] → writesWithin S scrLim = true → S.reg X = some (.reg X) → S.reg .r13 = some (.reg .r13) →
      S.reg .r14 = some (.reg .r14) → st'.pc = Host.addrOf (F.c.k + i') →
      edgeOk2 [] (evCl i .rdx .rcx) (evB i' r) 14 S Serial.writable = true →
      ((evCl i .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl i .rdx .rcx) (evB i' r)) = true →
      EvConf mo x w →
      EvM F (evB i' r) [] (v :: l) m mo g st' ∧ (EvAll F fun sk ↦ replay sk m v = none) ∧
        reg st'.data X = BitVec.ofNat 64 x ∧ WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) w ∧
          EvCur F l.length st'.data) := by
  have hrs : (evCl i .rdx .rcx).rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  have curS : ∀ {st' : MachineState} {S : SState}, Match ((evCl i .rdx .rcx).envAt F.c.k g st.data) S st'.data →
      WordAt st'.data.dmem (F.c.R + 176#64) 8 (g 45).toNat →
      (∀ l : List Region, l ⊆ F.own ++ F.ab → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      S.reg .r13 = some (.reg .r13) → S.reg .r14 = some (.reg .r14) → EvCur F l.length st'.data :=
    fun hm h176 ho e13 e14 ↦ by
    unfold EvCur
    rw [show reg _ .r13 = reg st.data .r13 from hm.regs .r13 _ e13]
    exact hcur.keep h rfl h176 (fun l hl ↦ ho l (by rwa [List.append_nil] at hl)) (hm.regs .r14 _ e14)
  refine ⟨fun hm hmem hws hb eax e13 e14 hpc hok hcov hn hl ↦ ?_, fun hm hmem ex e13 e14 hpc hok hcov ↦ ?_,
    fun hm hmem hw ex e13 e14 hpc hok hcov hcf ↦ ?_⟩
  · obtain ⟨h3, -, ho⟩ := h.store hL hK (r := 0) hlt hc w1 hb hm hmem hws hpc hok hcov
    exact ⟨h3.step fun s' gs w' gj a1 a2 ↦ (hput s' gs w' gj a1 a2).trans (put_plain hn hl), hm.regs .rax _ eax,
      curS hm h3.out ho e13 e14⟩
  · obtain ⟨h3, hfr, ho⟩ := h.store hL hK hlt hc w1 (b := true) (fun e ↦ by cases e) hm hmem (by decide) hpc hok hcov
    exact ⟨h3, (hm.regs X _ ex).trans hx, wordE_frame (by decide) w2 hfr, curS hm h3.out ho e13 e14⟩
  · refine ⟨h.toBlock hL hrs hm hw hpc hok hcov, fun s' gs w' gj a1 a2 ↦
      (hput s' gs w' gj a1 a2).trans (put_conflict hcf.1 hcf.2), (hm.regs X _ ex).trans hx, ?_, ?_⟩
    · rw [hm.dmem_eq_ro h.at2.wf hmem]
      exact w1
    · unfold EvCur
      rw [show reg _ .r13 = reg st.data .r13 from hm.regs .r13 _ e13]
      exact h.leaf_reg hL hrs hm hw e14 hcur

/-- **The store to a link's second cell**, from its page's slot. -/
theorem putB_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvM F (evPg 3269 .rax) [] (v :: l) m mo g st) (hlt : x < mo.used) (hput : EvPutOf F v m mo x w) (hg : PgAt x g)
    (hcx : reg st.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 x))
    (hx : reg st.data .r12 = BitVec.ofNat 64 x) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 528) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 800) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop}
    (kJ : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3383) l (stored mo x w) g' st' →
      reg st'.data .rax = okRax → EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      EvM F (evB 3366 3373) [] (v :: l) m (stored mo x w) g' st' → (mo.cells x).state = .linked →
      reg st'.data .r12 = BitVec.ofNat 64 x → WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) w →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvM F (evB 3284 3291) [] (v :: l) m mo g' st' →
      EvConf mo x w → (EvAll F fun sk ↦ replay sk m v = none) → reg st'.data .r12 = BitVec.ofNat 64 x →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) w → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨rcx, rdx, -, rbx, r12, r13, r14, hmem, hwr⟩ := wPg3269_f0
  refine h.page hp hL hlt hg hcx wPg3269 hwr hmem rdx rcx rfl wPg3269_0_3271.1 wPg3269_0_3271.2
    fun g2 st2 h2 _ hc hd hm2 ↦ ?_
  have hcur2 : EvCur F l.length st2.data := by
    unfold EvCur
    rw [show reg st2.data .r13 = reg st.data .r13 from hm2.regs .r13 _ r13]
    exact h.leaf_reg hL (rest := [(46, 8)]) rfl hm2 hwr r14 hcur
  rw [← hd] at w1 w2
  obtain ⟨toJ, toS, toC⟩ := h2.putKit hL hK hput hlt hc (X := .r12) ((hm2.regs .r12 _ r12).trans hx) w1 w2 hcur2
  obtain ⟨-, hV⟩ := h2.cellVals hL hlt hc
  obtain ⟨f0, f1, f2⟩ := h2.frameWord (rest := [(46, 32)]) rfl w1
  -- the tests
  have tW : ∀ {b : Bool}, _ → ((mo.cells x).state = .written ↔ b = false) := fun {b} hc ↦ cond_written (b := b) hV.s hc
  have tL : ∀ {b : Bool}, (SBool.not (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 14 28 1)) (.lit 1))).eval
      ((evCl 3271 .rdx .rcx).envAt F.c.k g2 st2.data) = b → ((mo.cells x).state = .linked ↔ b = false) :=
    fun {b} hc ↦ by
    rw [cond_state (E := (evCl 3271 .rdx .rcx).envAt F.c.k g2 st2.data) (s' := .linked) (b := !b) (zext8_state hV.s) rfl
      (by
        rw [← hc]
        exact (Bool.not_not _).symm), Bool.not_eq_true']
  have t0 : ∀ {b : Bool}, _ → ((mo.cells x).word.c0.lane = w.c0.lane ↔ b = false) := fun {b} hc ↦
    cond_lane (b := b) hV.c0 f0 hc
  have t1 : ∀ {b : Bool}, _ → ((mo.cells x).word.c1.lane = w.c1.lane ↔ b = false) := fun {b} hc ↦
    cond_lane (b := b) hV.c1 f1 hc
  have t2 : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.load 14 16 8) (.load 0 552 8)).eval
      ((evCl 3271 .rdx .rcx).envAt F.c.k g2 st2.data) = b → ((mo.cells x).word.c2.lane = w.c2.lane ↔ b = true) :=
    fun {b} hc ↦ by
    rw [cond_lane (E0 := (evCl 3271 .rdx .rcx).envAt F.c.k g2 st2.data) (b := !b) hV.c2 f2 (congrArg Bool.not hc),
      Bool.not_eq_false']
  refine At2.walkB hp h2.at2 wCl3271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
  · obtain ⟨eax, -, -, -, -, -, e13, e14, em, -⟩ := wCl3271_f0
    obtain ⟨q1, q2, q3⟩ := toJ (b := true) hm3 em (by decide) (fun e ↦ by cases e) eax e13 e14 hpc3 wCl3271_0_3383.1
      wCl3271_0_3383.2 (fun e ↦ absurd ((tW hc3.2.1).mp e.1) (by decide)) fun e ↦ absurd ((tL hc3.1).mp e) (by decide)
    exact kJ _ _ q1 q2 q3
  · obtain ⟨-, -, -, -, -, ex, e13, e14, em, -⟩ := wCl3271_f0
    obtain ⟨q1, q2, q3, q4⟩ := toS hm3 em ex e13 e14 hpc3 wCl3271_0_3366.1 wCl3271_0_3366.2
    exact kS _ _ q1 ((tL hc3.1).mpr rfl) q2 q3 q4
  · obtain ⟨-, -, -, -, ex, e13, e14, em, ew⟩ := wCl3271_f1
    have hcf : EvConf mo x w := ⟨(tW hc3.2.1).mpr rfl, fun e ↦ absurd ((t0 hc3.1).mp (by rw [e])) (by decide)⟩
    obtain ⟨q1, q2, q3, q4, q5⟩ := toC hm3 em ew ex e13 e14 hpc3 wCl3271_1_3284.1 wCl3271_1_3284.2 hcf
    exact kC _ _ q1 hcf q2 q3 q4 q5
  · obtain ⟨-, -, -, -, ex, e13, e14, em, ew⟩ := wCl3271_f2
    have hcf : EvConf mo x w := ⟨(tW hc3.2.2.1).mpr rfl, fun e ↦ absurd ((t1 hc3.1).mp (by rw [e])) (by decide)⟩
    obtain ⟨q1, q2, q3, q4, q5⟩ := toC hm3 em ew ex e13 e14 hpc3 wCl3271_2_3284.1 wCl3271_2_3284.2 hcf
    exact kC _ _ q1 hcf q2 q3 q4 q5
  · obtain ⟨eax, -, -, -, -, e13, e14, em, -⟩ := wCl3271_f3
    have hst : (mo.cells x).state = .written := (tW hc3.2.2.2.1).mpr rfl
    have hw : (mo.cells x).word = w :=
      word_ext ((t0 hc3.2.2.1).mpr rfl) ((t1 hc3.2.1).mpr rfl) ((t2 hc3.1).mpr rfl)
    obtain ⟨q1, q2, q3⟩ := toJ (b := false) hm3 em (by decide) (fun _ ↦ hst) eax e13 e14 hpc3 wCl3271_3_3383.1
      wCl3271_3_3383.2 (fun e ↦ e.2 hw) fun e ↦ absurd (hst.symm.trans e) (by decide)
    exact kJ _ _ q1 q2 q3
  · obtain ⟨-, -, -, -, ex, e13, e14, em, ew⟩ := wCl3271_f4
    have hcf : EvConf mo x w := ⟨(tW hc3.2.2.2.1).mpr rfl, fun e ↦ absurd ((t2 hc3.1).mp (by rw [e])) (by decide)⟩
    obtain ⟨q1, q2, q3, q4, q5⟩ := toC hm3 em ew ex e13 e14 hpc3 wCl3271_4_3284.1 wCl3271_4_3284.2 hcf
    exact kC _ _ q1 hcf q2 q3 q4 q5

/-- **The store to a link's first cell**, from its page's slot. -/
theorem putA_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvM F (evPg 3334 .rax) [] (v :: l) m mo g st) (hlt : x < mo.used) (hput : EvPutOf F v m mo x w) (hg : PgAt x g)
    (hcx : reg st.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 x))
    (hx : reg st.data .rbx = BitVec.ofNat 64 x) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 528) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 800) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop}
    (kJ : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3383) l (stored mo x w) g' st' →
      reg st'.data .rax = okRax → EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      EvM F (evB 3460 3467) [] (v :: l) m (stored mo x w) g' st' → (mo.cells x).state = .linked →
      reg st'.data .rbx = BitVec.ofNat 64 x → WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) w →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvM F (evB 3412 3419) [] (v :: l) m mo g' st' →
      EvConf mo x w → (EvAll F fun sk ↦ replay sk m v = none) → reg st'.data .rbx = BitVec.ofNat 64 x →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) w → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨rcx, rdx, -, rbx, r12, r13, r14, hmem, hwr⟩ := wPg3334_f0
  refine h.page hp hL hlt hg hcx wPg3334 hwr hmem rdx rcx rfl wPg3334_0_3336.1 wPg3334_0_3336.2
    fun g2 st2 h2 _ hc hd hm2 ↦ ?_
  have hcur2 : EvCur F l.length st2.data := by
    unfold EvCur
    rw [show reg st2.data .r13 = reg st.data .r13 from hm2.regs .r13 _ r13]
    exact h.leaf_reg hL (rest := [(46, 8)]) rfl hm2 hwr r14 hcur
  rw [← hd] at w1 w2
  obtain ⟨toJ, toS, toC⟩ := h2.putKit hL hK hput hlt hc (X := .rbx) ((hm2.regs .rbx _ rbx).trans hx) w1 w2 hcur2
  obtain ⟨-, hV⟩ := h2.cellVals hL hlt hc
  obtain ⟨f0, f1, f2⟩ := h2.frameWord (rest := [(46, 32)]) rfl w1
  -- the tests
  have tW : ∀ {b : Bool}, _ → ((mo.cells x).state = .written ↔ b = false) := fun {b} hc ↦ cond_written (b := b) hV.s hc
  have tL : ∀ {b : Bool}, _ → ((mo.cells x).state = .linked ↔ b = true) := fun {b} hc ↦
    cond_state (E := (evCl 3336 .rdx .rcx).envAt F.c.k g2 st2.data) (k := .lit 1) (s' := .linked) (b := b)
      (zext8_state hV.s) rfl hc
  have t0 : ∀ {b : Bool}, _ → ((mo.cells x).word.c0.lane = w.c0.lane ↔ b = false) := fun {b} hc ↦
    cond_lane (b := b) hV.c0 f0 hc
  have t1 : ∀ {b : Bool}, _ → ((mo.cells x).word.c1.lane = w.c1.lane ↔ b = false) := fun {b} hc ↦
    cond_lane (b := b) hV.c1 f1 hc
  have t2 : ∀ {b : Bool}, _ → ((mo.cells x).word.c2.lane = w.c2.lane ↔ b = false) := fun {b} hc ↦
    cond_lane (b := b) hV.c2 f2 hc
  refine At2.walkB hp h2.at2 wCl3336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
  · obtain ⟨-, -, -, -, ex, -, e13, e14, em, -⟩ := wCl3336_f0
    obtain ⟨q1, q2, q3, q4⟩ := toS hm3 em ex e13 e14 hpc3 wCl3336_0_3460.1 wCl3336_0_3460.2
    exact kS _ _ q1 ((tL hc3.1).mpr rfl) q2 q3 q4
  · obtain ⟨eax, -, -, -, -, -, e13, e14, em, -⟩ := wCl3336_f0
    obtain ⟨q1, q2, q3⟩ := toJ (b := true) hm3 em (by decide) (fun e ↦ by cases e) eax e13 e14 hpc3 wCl3336_0_3383.1
      wCl3336_0_3383.2 (fun e ↦ absurd ((tW hc3.2.1).mp e.1) (by decide)) fun e ↦ absurd ((tL hc3.1).mp e) (by decide)
    exact kJ _ _ q1 q2 q3
  · obtain ⟨-, -, -, ex, -, e13, e14, em, ew⟩ := wCl3336_f1
    have hcf : EvConf mo x w := ⟨(tW hc3.2.1).mpr rfl, fun e ↦ absurd ((t0 hc3.1).mp (by rw [e])) (by decide)⟩
    obtain ⟨q1, q2, q3, q4, q5⟩ := toC hm3 em ew ex e13 e14 hpc3 wCl3336_1_3412.1 wCl3336_1_3412.2 hcf
    exact kC _ _ q1 hcf q2 q3 q4 q5
  · obtain ⟨-, -, -, ex, -, e13, e14, em, ew⟩ := wCl3336_f2
    have hcf : EvConf mo x w := ⟨(tW hc3.2.2.1).mpr rfl, fun e ↦ absurd ((t1 hc3.1).mp (by rw [e])) (by decide)⟩
    obtain ⟨q1, q2, q3, q4, q5⟩ := toC hm3 em ew ex e13 e14 hpc3 wCl3336_2_3412.1 wCl3336_2_3412.2 hcf
    exact kC _ _ q1 hcf q2 q3 q4 q5
  · obtain ⟨-, -, -, ex, -, e13, e14, em, ew⟩ := wCl3336_f3
    have hcf : EvConf mo x w := ⟨(tW hc3.2.2.2.1).mpr rfl, fun e ↦ absurd ((t2 hc3.1).mp (by rw [e])) (by decide)⟩
    obtain ⟨q1, q2, q3, q4, q5⟩ := toC hm3 em ew ex e13 e14 hpc3 wCl3336_3_3412.1 wCl3336_3_3412.2 hcf
    exact kC _ _ q1 hcf q2 q3 q4 q5
  · obtain ⟨eax, -, -, -, -, e13, e14, em, -⟩ := wCl3336_f4
    have hst : (mo.cells x).state = .written := (tW hc3.2.2.2.1).mpr rfl
    have hw : (mo.cells x).word = w :=
      word_ext ((t0 hc3.2.2.1).mpr rfl) ((t1 hc3.2.1).mpr rfl) ((t2 hc3.1).mpr rfl)
    obtain ⟨q1, q2, q3⟩ := toJ (b := false) hm3 em (by decide) (fun _ ↦ hst) eax e13 e14 hpc3 wCl3336_4_3383.1
      wCl3336_4_3383.2 (fun e ↦ e.2 hw) fun e ↦ absurd (hst.symm.trans e) (by decide)
    exact kJ _ _ q1 q2 q3

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
