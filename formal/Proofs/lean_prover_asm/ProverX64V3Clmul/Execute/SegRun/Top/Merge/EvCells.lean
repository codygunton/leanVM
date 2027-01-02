module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvHeld

/-!
# The merge's events in `segments::run` (x86-64): a link's cells

A link of two cells the merge writes, `Mem::deref_cell`:

- `readA_step`: the first cell, from its page's slot (`3246`): written, a store of its word to the second;
- `readB_step`: the second one (`3311`), the first not written: written, a store of its word to the first;
- neither: `Mem::link`'s block (`3058`).

A store to a cell past `used` goes by `Mem::grow`'s block (`3432`, `3444`), else to the cell's page's slot (`3269`,
`3334`); its word is in the frame at `528` and `800` (`copy_words`). `EvPutOf`: the replay is that
store.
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
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverX64V3Clmul.Execute.SegWalk (WordE)

@[expose] public section

/-- The copy of a cell's word to the frame's `528` and `800`. -/
def copyMem : List Write :=
  [⟨0, 544, 8, .load 14 8 8⟩, ⟨0, 536, 8, .load 14 0 8⟩, ⟨0, 552, 8, .load 14 16 8⟩, ⟨0, 816, 8, .load 14 8 8⟩,
    ⟨0, 808, 8, .load 14 0 8⟩, ⟨0, 824, 8, .load 14 16 8⟩]

end

public section

variable [Host] {F : EvFix} {l : List Event} {m : Mem GPow} {g : Nat → BitVec 64} {st : MachineState} {a b : Nat}

/-- **A leaf that copies the cell's word** leaves it in the frame at `528` and `800`. -/
theorem copy_words [ObPin] {i : Nat} {pg of : Reg64} (hL : Layout F.c) (h : EvS F (evCl i pg of) l m g st) (ha : a < m.used)
    (hc : ClAt a g st.data.dmem) {S : SState} {st' : MachineState}
    (hm : Match ((evCl i pg of).envAt F.c.k g st.data) S st'.data) (hmem : S.mem = copyMem) :
    WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) (m.cells a).word ∧
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) (m.cells a).word := by
  obtain ⟨-, hV⟩ := h.cellVals hL ha hc
  have hR := regions_of h.base (C := evCl i pg of) (rest := [outR, (46, 32)]) rfl
  have h0 : ((evCl i pg of).envAt F.c.k g st.data).regions[0]? = some (F.c.R - 8#64, 2456) := by
    show ((evCl i pg of).regions g)[0]? = _
    rw [hR]
    rfl
  have one : ∀ {o x : Nat} {L : UInt64}, o + 16 ≤ 2456 → (⟨0, o + 8, 8, .load 14 x 8⟩ : Write) ∈ copyMem →
      (Sym.load 14 x 8).eval ((evCl i pg of).envAt F.c.k g st.data) = BitVec.ofNat 64 L.toNat →
      WordAt st'.data.dmem (F.c.R + BitVec.ofNat 64 o) 8 L.toNat := fun {o x L} ho hin hx ↦
    frame_written hm h0 hmem (by decide) hin (by omega) hx L.toNat_lt (L.toNat_lt.trans_eq (by norm_num))
  have at8 : ∀ o : Nat, F.c.R + BitVec.ofNat 64 o + 8#64 = F.c.R + BitVec.ofNat 64 (o + 8) := fun o ↦ by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have at16 : ∀ o : Nat, F.c.R + BitVec.ofNat 64 o + 16#64 = F.c.R + BitVec.ofNat 64 (o + 16) := fun o ↦ by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
  unfold WordE
  rw [at8, at8, at16, at16]
  exact ⟨⟨one (o := 528) (by decide) (by decide) hV.c0, one (o := 536) (by decide) (by decide) hV.c1,
    one (o := 544) (by decide) (by decide) hV.c2⟩, one (o := 800) (by decide) (by decide) hV.c0,
    one (o := 808) (by decide) (by decide) hV.c1, one (o := 816) (by decide) (by decide) hV.c2⟩

/-- The replay of a link of two cells the merge writes. -/
theorem evAll_deref (ha : EvSkip F a false) (hb : EvSkip F b false) :
    EvAll F fun sk ↦ replay sk m (.link a b) = (m.derefCell a b).toOption :=
  fun s' gs w gj a1 a2 ↦ replay_deref (ha s' gs w gj a1 a2) (hb s' gs w gj a1 a2)

/-- **The first cell of a link**, from its page's slot. -/
theorem readA_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (h : EvS F (evPg 3246 .rcx) (.link a b :: l) m g st)
    (ha : a < m.used) (hb : b < 2 ^ 32) (sa : EvSkip F a false) (sb : EvSkip F b false) (hg : PgAt a g)
    (hdx : reg st.data .rdx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a)) (hk : EvLk m a b st.data)
    (hcur : EvCur F l.length st.data) {R : MachineState → Prop}
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evB 3058 3064) (.link a b :: l) m g' st' →
      (EvAll F fun sk ↦ replay sk m (.link a b) = some (m.link a b)) → reg st'.data .rbx = BitVec.ofNat 64 a →
      reg st'.data .r12 = BitVec.ofNat 64 b → EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kB : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evPg 3311 .rcx) (.link a b :: l) m g' st' →
      (m.cells a).state ≠ .written → b < m.used → PgAt b g' →
      reg st'.data .rdx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 b) → EvLk m a b st'.data →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kG : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evB 3432 3437) (.link a b :: l) m g' st' →
      m.used ≤ b → EvPutOf F (.link a b) m m b (m.cells a).word → reg st'.data .r12 = BitVec.ofNat 64 b →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) (m.cells a).word →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) (m.cells a).word → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st')
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evPg 3269 .rax) (.link a b :: l) m g' st' →
      b < m.used → EvPutOf F (.link a b) m m b (m.cells a).word → PgAt b g' →
      reg st'.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 b) → reg st'.data .r12 = BitVec.ofNat 64 b →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) (m.cells a).word →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) (m.cells a).word → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨rcx, rdx, -, rbx, r12, r13, r14, hmem, hwr⟩ := wPg3246_f0
  obtain ⟨kax, ksi⟩ := wPg3246_k
  refine h.page hp hL ha hg hdx wPg3246 hwr hmem rcx rdx rfl wPg3246_0_3248.1 wPg3246_0_3248.2
    fun g2 st2 h2 _ hc _ hm2 ↦ ?_
  have hrs2 : (evCl 3248 .rcx .rdx).rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  have hcur2 : EvCur F l.length st2.data := by
    unfold EvCur
    rw [show reg st2.data .r13 = reg st.data .r13 from hm2.regs .r13 _ r13]
    exact h.leaf_reg hL (rest := [(46, 8)]) rfl hm2 hwr r14 hcur
  have xax : reg st2.data .rax = BitVec.ofNat 64 m.used := (hm2.regs .rax _ kax).trans hk.rax
  have xsi : reg st2.data .rsi = BitVec.ofNat 64 m.pages := (hm2.regs .rsi _ ksi).trans hk.rsi
  have xbx : reg st2.data .rbx = BitVec.ofNat 64 a := (hm2.regs .rbx _ rbx).trans hk.rbx
  have x12 : reg st2.data .r12 = BitVec.ofNat 64 b := (hm2.regs .r12 _ r12).trans hk.r12
  obtain ⟨-, hV⟩ := h2.cellVals hL ha hc
  obtain ⟨g64, g66, hu, hpg, hcell⟩ := h2.cell hL hrs2 evT_memW
  have hb64 := Nat.lt_trans hb (show 2 ^ 32 < 2 ^ 64 by norm_num)
  have eT : (Sym.un .trunc .W32 (.reg .r12)).eval ((evCl 3248 .rcx .rdx).envAt F.c.k g2 st2.data) = BitVec.ofNat 64 b :=
    trunc_u32 (x := .reg .r12) x12 hb
  have ed : (Sym.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)).eval
      ((evCl 3248 .rcx .rdx).envAt F.c.k g2 st2.data) = BitVec.ofNat 64 (b / pageCells) := by
    show BinOp.apply .shr .W32 ((Sym.un .trunc .W32 (.reg .r12)).eval _) (BitVec.ofNat 64 16) = _
    rw [eT, ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.shr16 hb]
  have ez : (Sym.un (.zext .W16) .W32 (.reg .r12)).eval ((evCl 3248 .rcx .rdx).envAt F.c.k g2 st2.data) =
      UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 b) := by
    show UnOp.apply (.zext .W16) .W32 (reg st2.data .r12) = _
    rw [x12]
  have cur : ∀ {S : SState} {st' : MachineState}, Match ((evCl 3248 .rcx .rdx).envAt F.c.k g2 st2.data) S st'.data →
      writesWithin S scrLim = true → S.reg .r13 = some (.reg .r13) → S.reg .r14 = some (.reg .r14) →
      EvCur F l.length st'.data := fun hm hw e13 e14 ↦ by
    unfold EvCur
    rw [show reg _ .r13 = reg st2.data .r13 from hm.regs .r13 _ e13]
    exact h2.leaf_reg hL hrs2 hm hw e14 hcur2
  -- the tests
  have tW : ∀ {r : Bool}, _ → ((m.cells a).state = .written ↔ r = false) := fun {r} hc ↦
    cond_written8 (b := r) hV.s hc
  have tU : ∀ {r : Bool}, _ → (m.used ≤ b ↔ r = true) := fun {r} hc ↦
    cond_used (E := (evCl 3248 .rcx .rdx).envAt F.c.k g2 st2.data) (a := .reg .rax) (k := .reg .r12) (b := r) xax x12 hu
      hb64 hc
  have put : (m.cells a).state = .written → EvPutOf F (.link a b) m m b (m.cells a).word := fun hst s' gs w gj a1 a2 ↦
    (evAll_deref sa sb s' gs w gj a1 a2).trans (by rw [deref_left ha hst])
  refine At2.walkB hp h2.at2 wCl3248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
  · obtain ⟨-, ebx, e12, e13, e14, -, ew⟩ := wCl3248_f0
    have hst : (m.cells a).state ≠ .written := fun e ↦ absurd ((tW hc3.2.1).mp e) (by decide)
    refine kL _ _ (h2.toBlock hL hrs2 hm3 ew hpc3 wCl3248_0_3058.1 wCl3248_0_3058.2) (fun s' gs w gj a1 a2 ↦ ?_)
      ((hm3.regs .rbx _ ebx).trans xbx) ((hm3.regs .r12 _ e12).trans x12) (cur hm3 ew e13 e14)
    refine (evAll_deref sa sb s' gs w gj a1 a2).trans ?_
    rw [deref_link (fun hh ↦ hst hh.2) fun hh ↦ absurd hh.1 (Nat.not_lt.mpr ((tU hc3.1).mpr rfl))]
    rfl
  · have hb' : ¬ m.used ≤ b := fun h' ↦ absurd ((tU hc3.2.1).mp h') (by decide)
    have hp' := cond_page (E := (evCl 3248 .rcx .rdx).envAt F.c.k g2 st2.data) (b := true) (a := .var 66)
      (k := .un .trunc .W32 (.reg .r12)) g66 eT hpg hb hc3.1
    exact absurd (hp'.mp (hcell b (Nat.not_le.mp hb')).1) (by decide)
  · obtain ⟨ecx, edx, esi, edi, -, ebx, e12, e13, e14, -, ew⟩ := wCl3248_f2
    have hst : (m.cells a).state ≠ .written := fun e ↦ absurd ((tW hc3.2.2.1).mp e) (by decide)
    have hbu : b < m.used := Nat.not_le.mp fun h' ↦ absurd ((tU hc3.2.1).mp h') (by decide)
    obtain ⟨h3, hg3⟩ := h2.toPage hL hrs2 evT_memW hm3 ew hpc3 (gs := wCl3248_σ2_3311) (by decide) wCl3248_2_3311.1
      wCl3248_2_3311.2 rfl rfl hbu (slot_eval rfl eT hb) (hm3.regs .rcx _ ecx) ((hm3.regs .rdi _ edi).trans ed)
    exact kB _ _ h3 hst hbu hg3 ((hm3.regs .rdx _ edx).trans ez)
      ⟨(hm3.regs .rax _ wCl3248_k).trans xax, (hm3.regs .rbx _ ebx).trans xbx, (hm3.regs .r12 _ e12).trans x12,
        (hm3.regs .rsi _ esi).trans g66⟩ (cur hm3 ew e13 e14)
  · obtain ⟨-, -, -, -, e12, e13, e14, em, ew⟩ := wCl3248_f3
    obtain ⟨w1, w2⟩ := copy_words hL h2 ha hc hm3 em
    exact kG _ _ (h2.toBlock hL hrs2 hm3 ew hpc3 wCl3248_3_3432.1 wCl3248_3_3432.2) ((tU hc3.1).mpr rfl)
      (put ((tW hc3.2.1).mpr rfl)) ((hm3.regs .r12 _ e12).trans x12) w1 w2 (cur hm3 ew e13 e14)
  · have hb' : ¬ m.used ≤ b := fun h' ↦ absurd ((tU hc3.2.1).mp h') (by decide)
    have hp' := cond_page (E := (evCl 3248 .rcx .rdx).envAt F.c.k g2 st2.data) (b := true) (a := .reg .rsi)
      (k := .un .trunc .W32 (.reg .r12)) xsi eT hpg hb hc3.1
    exact absurd (hp'.mp (hcell b (Nat.not_le.mp hb')).1) (by decide)
  · obtain ⟨eax, ecx, -, edi, -, -, e12, e13, e14, em, ew⟩ := wCl3248_f5
    have hbu : b < m.used := Nat.not_le.mp fun h' ↦ absurd ((tU hc3.2.1).mp h') (by decide)
    obtain ⟨w1, w2⟩ := copy_words hL h2 ha hc hm3 em
    obtain ⟨h3, hg3⟩ := h2.toPage hL hrs2 evT_memW hm3 ew hpc3 (gs := wCl3248_σ5_3269) (by decide) wCl3248_5_3269.1
      wCl3248_5_3269.2 rfl rfl hbu (slot_eval rfl eT hb) (hm3.regs .rax _ eax) ((hm3.regs .rdi _ edi).trans ed)
    exact kS _ _ h3 hbu (put ((tW hc3.2.2.1).mpr rfl)) hg3 ((hm3.regs .rcx _ ecx).trans ez)
      ((hm3.regs .r12 _ e12).trans x12) w1 w2 (cur hm3 ew e13 e14)

/-- **The second cell of a link**, from its page's slot, the first one not written. -/
theorem readB_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (h : EvS F (evPg 3311 .rcx) (.link a b :: l) m g st)
    (hna : ¬(a < m.used ∧ (m.cells a).state = .written)) (hbu : b < m.used) (ha : a < 2 ^ 32) (sa : EvSkip F a false)
    (sb : EvSkip F b false) (hg : PgAt b g)
    (hdx : reg st.data .rdx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 b)) (hk : EvLk m a b st.data)
    (hcur : EvCur F l.length st.data) {R : MachineState → Prop}
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evB 3058 3064) (.link a b :: l) m g' st' →
      (EvAll F fun sk ↦ replay sk m (.link a b) = some (m.link a b)) → reg st'.data .rbx = BitVec.ofNat 64 a →
      reg st'.data .r12 = BitVec.ofNat 64 b → EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kG : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evB 3444 3449) (.link a b :: l) m g' st' →
      m.used ≤ a → EvPutOf F (.link a b) m m a (m.cells b).word → reg st'.data .rbx = BitVec.ofNat 64 a →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) (m.cells b).word →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) (m.cells b).word → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st')
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evPg 3334 .rax) (.link a b :: l) m g' st' →
      a < m.used → EvPutOf F (.link a b) m m a (m.cells b).word → PgAt a g' →
      reg st'.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a) → reg st'.data .rbx = BitVec.ofNat 64 a →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) (m.cells b).word →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) (m.cells b).word → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨rcx, rdx, -, rbx, r12, r13, r14, hmem, hwr⟩ := wPg3311_f0
  obtain ⟨kax, ksi⟩ := wPg3311_k
  refine h.page hp hL hbu hg hdx wPg3311 hwr hmem rcx rdx rfl wPg3311_0_3313.1 wPg3311_0_3313.2
    fun g2 st2 h2 _ hc _ hm2 ↦ ?_
  have hrs2 : (evCl 3313 .rcx .rdx).rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  have hcur2 : EvCur F l.length st2.data := by
    unfold EvCur
    rw [show reg st2.data .r13 = reg st.data .r13 from hm2.regs .r13 _ r13]
    exact h.leaf_reg hL (rest := [(46, 8)]) rfl hm2 hwr r14 hcur
  have xax : reg st2.data .rax = BitVec.ofNat 64 m.used := (hm2.regs .rax _ kax).trans hk.rax
  have xsi : reg st2.data .rsi = BitVec.ofNat 64 m.pages := (hm2.regs .rsi _ ksi).trans hk.rsi
  have xbx : reg st2.data .rbx = BitVec.ofNat 64 a := (hm2.regs .rbx _ rbx).trans hk.rbx
  have x12 : reg st2.data .r12 = BitVec.ofNat 64 b := (hm2.regs .r12 _ r12).trans hk.r12
  obtain ⟨-, hV⟩ := h2.cellVals hL hbu hc
  obtain ⟨-, -, hu, hpg, hcell⟩ := h2.cell hL hrs2 evT_memW
  have ha64 := Nat.lt_trans ha (show 2 ^ 32 < 2 ^ 64 by norm_num)
  have eT : (Sym.un .trunc .W32 (.reg .rbx)).eval ((evCl 3313 .rcx .rdx).envAt F.c.k g2 st2.data) = BitVec.ofNat 64 a :=
    trunc_u32 (x := .reg .rbx) xbx ha
  have ed : (Sym.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)).eval
      ((evCl 3313 .rcx .rdx).envAt F.c.k g2 st2.data) = BitVec.ofNat 64 (a / pageCells) := by
    show BinOp.apply .shr .W32 ((Sym.un .trunc .W32 (.reg .rbx)).eval _) (BitVec.ofNat 64 16) = _
    rw [eT, ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.shr16 ha]
  have ez : (Sym.un (.zext .W16) .W32 (.reg .rbx)).eval ((evCl 3313 .rcx .rdx).envAt F.c.k g2 st2.data) =
      UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a) := by
    show UnOp.apply (.zext .W16) .W32 (reg st2.data .rbx) = _
    rw [xbx]
  have cur : ∀ {S : SState} {st' : MachineState}, Match ((evCl 3313 .rcx .rdx).envAt F.c.k g2 st2.data) S st'.data →
      writesWithin S scrLim = true → S.reg .r13 = some (.reg .r13) → S.reg .r14 = some (.reg .r14) →
      EvCur F l.length st'.data := fun hm hw e13 e14 ↦ by
    unfold EvCur
    rw [show reg _ .r13 = reg st2.data .r13 from hm.regs .r13 _ e13]
    exact h2.leaf_reg hL hrs2 hm hw e14 hcur2
  -- the tests
  have tW : ∀ {r : Bool}, _ → ((m.cells b).state = .written ↔ r = false) := fun {r} hc ↦
    cond_written8 (b := r) hV.s hc
  have tU : ∀ {r : Bool}, _ → (m.used ≤ a ↔ r = true) := fun {r} hc ↦
    cond_used (E := (evCl 3313 .rcx .rdx).envAt F.c.k g2 st2.data) (a := .reg .rax) (k := .reg .rbx) (b := r) xax xbx hu
      ha64 hc
  have put : (m.cells b).state = .written → EvPutOf F (.link a b) m m a (m.cells b).word := fun hst s' gs w gj a1 a2 ↦
    (evAll_deref sa sb s' gs w gj a1 a2).trans (by rw [deref_right hna hbu hst])
  refine At2.walkB hp h2.at2 wCl3313 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
  · obtain ⟨-, ebx, e12, e13, e14, -, ew⟩ := wCl3313_f0
    refine kL _ _ (h2.toBlock hL hrs2 hm3 ew hpc3 wCl3313_0_3058.1 wCl3313_0_3058.2) (fun s' gs w gj a1 a2 ↦ ?_)
      ((hm3.regs .rbx _ ebx).trans xbx) ((hm3.regs .r12 _ e12).trans x12) (cur hm3 ew e13 e14)
    refine (evAll_deref sa sb s' gs w gj a1 a2).trans ?_
    rw [deref_link hna fun hh ↦ absurd ((tW hc3.1).mp hh.2) (by decide)]
    rfl
  · obtain ⟨-, -, -, ebx, -, e13, e14, em, ew⟩ := wCl3313_f1
    obtain ⟨w1, w2⟩ := copy_words hL h2 hbu hc hm3 em
    exact kG _ _ (h2.toBlock hL hrs2 hm3 ew hpc3 wCl3313_1_3444.1 wCl3313_1_3444.2) ((tU hc3.1).mpr rfl)
      (put ((tW hc3.2.1).mpr rfl)) ((hm3.regs .rbx _ ebx).trans xbx) w1 w2 (cur hm3 ew e13 e14)
  · have ha' : ¬ m.used ≤ a := fun h' ↦ absurd ((tU hc3.2.1).mp h') (by decide)
    have hp' := cond_page (E := (evCl 3313 .rcx .rdx).envAt F.c.k g2 st2.data) (b := true) (a := .reg .rsi)
      (k := .un .trunc .W32 (.reg .rbx)) xsi eT hpg ha hc3.1
    exact absurd (hp'.mp (hcell a (Nat.not_le.mp ha')).1) (by decide)
  · obtain ⟨eax, ecx, -, edi, -, ebx, -, e13, e14, em, ew⟩ := wCl3313_f3
    have hau : a < m.used := Nat.not_le.mp fun h' ↦ absurd ((tU hc3.2.1).mp h') (by decide)
    obtain ⟨w1, w2⟩ := copy_words hL h2 hbu hc hm3 em
    obtain ⟨h3, hg3⟩ := h2.toPage hL hrs2 evT_memW hm3 ew hpc3 (gs := wCl3313_σ3_3334) (by decide) wCl3313_3_3334.1
      wCl3313_3_3334.2 rfl rfl hau (slot_eval rfl eT ha) (hm3.regs .rax _ eax) ((hm3.regs .rdi _ edi).trans ed)
    exact kS _ _ h3 hau (put ((tW hc3.2.2.1).mpr rfl)) hg3 ((hm3.regs .rcx _ ecx).trans ez)
      ((hm3.regs .rbx _ ebx).trans xbx) w1 w2 (cur hm3 ew e13 e14)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
