module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvPage
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvVals

/-!
# The merge's events in `segments::run` (x86-64): an event's read (`3070`), a store and an unwritten cell

The walk from `3070` reads the event's tag, tests its cell against the next segment's first frame and against `used`,
and goes to the cell's page. By the event:

- `readU_step` (`Unwritten a`): skipped or uncovered, the next event; or the page's slot (`3187`);
- `readP_step` (`Put a w`): skipped, the next event; past `used`, `Mem::grow`'s block (`3406`); or the slot (`3120`),
  the word in the frame at `448` and `704`.

`cond_tag0`, `cond_tag1`: the tag's tests; the leaves of the other tags do not occur.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event inRange)
open ProverX64V3Clmul.Execute.Ends (writesWords)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun (EventAt pageCells)
open ProverX64V3Clmul.Execute.SegWalk (WordE)

/-- A condition is among a leaf's. -/
macro "in_conds" : tactic => `(tactic| repeat first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)

public section

section
variable [Host] {E : Env} {x : Sym} {t : Nat}

/-- `test eax, eax`: the tag is `0`. -/
theorem cond_tag0 (hx : x.eval E = BitVec.ofNat 64 t) (ht : t = 0 ∨ t = 1 ∨ t = 2) :
    (SBool.cmp .eq .W32 (.bin .and .W32 x x) (.lit 0)).eval E = decide (t = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (x.eval E) (x.eval E)) (BitVec.ofNat 64 0) = _
  rw [hx]
  rcases ht with rfl | rfl | rfl <;> decide +kernel

/-- `cmp eax, 1`: the tag is not `1`. -/
theorem cond_tag1 (hx : x.eval E = BitVec.ofNat 64 t) (ht : t = 0 ∨ t = 1 ∨ t = 2) :
    (SBool.not (.cmp .eq .W32 x (.lit 1))).eval E = !decide (t = 1) := by
  show (!CmpOp.apply .eq .W32 (x.eval E) (BitVec.ofNat 64 1)) = _
  rw [hx]
  rcases ht with rfl | rfl | rfl <;> decide +kernel

end

variable [Host] {F : EvFix} {l : List Event} {m : Mem GPow} {g : Nat → BitVec 64} {st : MachineState}
  {a : Nat}

omit [Host] in
/-- `a` is not between `lo` and `hi`. -/
theorem inRange_false {lo hi : Nat} (h : a < lo ∨ ¬ a < hi) : inRange (lo, hi) a = false := by
  refine Bool.eq_false_iff.mpr fun h' ↦ ?_
  obtain ⟨h1, h2⟩ := inRange_iff.mp h'
  exact h.elim (fun h ↦ absurd h1 (Nat.not_le.mpr h)) fun h ↦ h h2

/-- The loop's registers at the event's read. -/
theorem EvReg.cur {K : Nat} (hr : EvReg F.c (K + 1) (g 46) st.data) (h13 : reg st.data .r13 = g 46 + 8#64) :
    EvReg F.c K (reg st.data .r13 + 24#64) st.data := by
  rw [h13, BitVec.add_assoc]
  exact hr.next

/-- **`Unwritten a`** at its read. -/
theorem readU_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (h : EvS F cEv (.unwritten a :: l) m g st)
    (hv : EventAt st.data.dmem (g 46) (.unwritten a)) (hr : EvReg F.c (l.length + 1) (g 46) st.data)
    (h13 : reg st.data .r13 = g 46 + 8#64) {R : MachineState → Prop}
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m g' st' → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st')
    (kP : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evPg 3187 .rcx) (.unwritten a :: l) m g' st' →
      a < m.used → EvSkip F a false → PgAt a g' → reg st'.data .rax = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a) →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrs : cEv.rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  obtain ⟨lo, hi, hlo, hhi, w160, w36, hsk⟩ := h.skips
  obtain ⟨e160, e36, hld⟩ := h.read w160 w36
  obtain ⟨v0, v4⟩ := hv
  have e0 := hld (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact v0)
  have e4 := hld (o := 4) v4
  have ha : a < 2 ^ 32 := (word4_lt v4).trans_eq (by norm_num)
  obtain ⟨g64, g66, hu, hpg, hcell⟩ := h.cell hL hrs evT_memW
  have t0 := cond_tag0 e0 (.inr (.inr rfl))
  have t1 := cond_tag1 e0 (.inr (.inr rfl))
  -- the leaves of the other tags
  have d0 : ∀ {cs : List (SBool × Bool)} {S : SState} {sp : Stop},
      (SBool.cmp .eq .W32 (.bin .and .W32 (.load 14 0 4) (.load 14 0 4)) (.lit 0), true) ∈ cs →
      ∀ st', (Leaf.mk cs S sp).Holds (cEv.envAt F.c.k g st.data) F.c.k st' → Eventually (step1 Host.exe) R st' :=
    fun hin st' ⟨_, hc, _⟩ ↦ absurd ((mem_of_allOf hc hin).symm.trans t0) (by decide)
  have d1 : ∀ {cs : List (SBool × Bool)} {S : SState} {sp : Stop},
      (SBool.not (.cmp .eq .W32 (.load 14 0 4) (.lit 1)), false) ∈ cs →
      ∀ st', (Leaf.mk cs S sp).Holds (cEv.envAt F.c.k g st.data) F.c.k st' → Eventually (step1 Host.exe) R st' :=
    fun hin st' ⟨_, hc, _⟩ ↦ absurd ((mem_of_allOf hc hin).symm.trans t1) (by decide)
  -- to the next event, the memory as it is
  have toL : ∀ {S : SState} {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) S st'.data →
      writesWithin S scrLim = true → S.reg .r13 = some (.reg .r13) → S.reg .r14 = some (.reg .r14) →
      st'.pc = Host.addrOf (F.c.k + 3064) → edgeOk2 [] cEv (evJ 3064) 14 S Serial.writable = true →
      (EvSkip F a true ∨ m.used ≤ a) → Eventually (step1 Host.exe) R st' := fun hm hw r13 r14 hpc hok hs ↦ by
    have h1 := h.toJoin hL hrs hm hw hpc hok wEv_4_3064.2
    refine kL _ _ (h1.step fun s' gs w gj a1 a2 ↦ ?_) ?_
    · show ProverAsm.Model.Segments.replay _ m _ = _
      rw [replay_unwritten]
      refine ite_eq_right_of_eq_false _ _ (eq_false fun ⟨b1, b2, _⟩ ↦ ?_)
      rcases hs with hs | hs
      · exact absurd ((hs s' gs w gj a1 a2).symm.trans b1) (by decide)
      · omega
    · unfold EvCur
      rw [show reg _ .r13 = reg st.data .r13 from hm.regs .r13 _ r13]
      exact h.leaf_reg hL hrs hm hw r14 (hr.cur h13)
  -- to the page's slot
  have toP : ∀ {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) wEv.S6 st'.data →
      st'.pc = Host.addrOf (F.c.k + 3187) → a < m.used → EvSkip F a false → Eventually (step1 Host.exe) R st' :=
    fun hm hpc hlt hs ↦ by
    obtain ⟨rax, rbx, rcx, rsi, rdi, -, r12, r13, r14, hmem, hw⟩ := wEv_f6
    have ed : (Sym.bin .shr .W32 (.load 14 4 4) (.lit 16)).eval (cEv.envAt F.c.k g st.data) =
        BitVec.ofNat 64 (a / pageCells) := by
      show BinOp.apply .shr .W32 ((Sym.load 14 4 4).eval _) (BitVec.ofNat 64 16) = _
      rw [e4, ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.shr16 ha]
    obtain ⟨h1, h2⟩ := h.toPage hL hrs evT_memW hm hw hpc (gs := wEv_σ6_3187) (by decide) wEv_6_3187.1 wEv_6_3187.2
      rfl rfl hlt (slot_eval rfl e4 ha) (hm.regs .rcx _ rcx) ((hm.regs .rdi _ rdi).trans ed)
    refine kP _ _ h1 hlt hs h2 ((hm.regs .rax _ rax).trans ?_) ?_
    · show UnOp.apply (.zext .W16) .W32 ((Sym.load 14 4 4).eval _) = _
      rw [e4]
    · unfold EvCur
      rw [show reg _ .r13 = reg st.data .r13 from hm.regs .r13 _ r13]
      exact h.leaf_reg hL hrs hm hw r14 (hr.cur h13)
  -- the tests
  have cL : ∀ {b : Bool}, _ → (a < lo ↔ b = true) := fun {b} hc ↦
    cond_lo (E := cEv.envAt F.c.k g st.data) (b := b) e160 e4 hlo ha hc
  have cH : ∀ {b : Bool}, _ → (a < hi ↔ b = true) := fun {b} hc ↦
    cond_hi (E := cEv.envAt F.c.k g st.data) (b := b) e36 e4 hhi ha hc
  have cU : ∀ {b : Bool}, _ → (m.used ≤ a ↔ b = true) := fun {b} hc ↦
    cond_used (E := cEv.envAt F.c.k g st.data) (b := b) (a := .var 64) g64 e4 hu (Nat.lt_trans ha (by norm_num)) hc
  have cP : ∀ {b : Bool}, _ → (a / pageCells < m.pages ↔ b = false) := fun {b} hc ↦
    cond_page (E := cEv.envAt F.c.k g st.data) (b := b) (a := .var 66) g66 e4 hpg ha hc
  have panic : m.pages ≤ a / pageCells → a < m.used → False := fun h1 h2 ↦ absurd (hcell a h2).1 (Nat.not_lt.mpr h1)
  refine At2.walkB hp h.at2 wEv (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial⟩)
    ⟨d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds),
      d0 (by in_conds), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds),
      d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds),
      d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds),
      d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), d1 (by in_conds), trivial⟩
  · -- below the frame, uncovered
    obtain ⟨-, -, -, -, r13, r14, -, hw⟩ := wEv_f4
    exact toL hm hw r13 r14 hpc wEv_4_3064.1 (.inr ((cU hc.1).mpr rfl))
  · -- a page past the pages: the cell is covered
    exact (panic (Nat.not_lt.mp fun h' ↦ absurd ((cP hc.1).mp h') (by decide))
      (Nat.not_le.mp fun h' ↦ absurd ((cU hc.2.1).mp h') (by decide))).elim
  · -- below the frame, covered
    have hs := hsk a
    rw [inRange_false (.inl ((cL hc.2.2.1).mpr rfl))] at hs
    exact toP hm hpc (Nat.not_le.mp fun h' ↦ absurd ((cU hc.2.1).mp h') (by decide)) hs
  · -- in the frame
    obtain ⟨-, -, -, -, r13, r14, -, hw⟩ := wEv_f7
    have hs := hsk a
    rw [inRange_iff.mpr ⟨Nat.not_lt.mp fun h' ↦ absurd ((cL hc.2.1).mp h') (by decide), (cH hc.1).mpr rfl⟩] at hs
    exact toL hm hw r13 r14 hpc wEv_7_3064.1 (.inl hs)
  · -- past the frame, uncovered
    obtain ⟨-, -, -, -, r13, r14, -, hw⟩ := wEv_f4
    exact toL hm hw r13 r14 hpc wEv_4_3064.1 (.inr ((cU hc.1).mpr rfl))
  · exact (panic (Nat.not_lt.mp fun h' ↦ absurd ((cP hc.1).mp h') (by decide))
      (Nat.not_le.mp fun h' ↦ absurd ((cU hc.2.1).mp h') (by decide))).elim
  · -- past the frame, covered
    have hs := hsk a
    rw [inRange_false (.inr fun h' ↦ absurd ((cH hc.2.2.1).mp h') (by decide))] at hs
    exact toP hm hpc (Nat.not_le.mp fun h' ↦ absurd ((cU hc.2.1).mp h') (by decide)) hs

/-- A word of memory's lanes as `Put`'s event holds them, copied to the frame's word `o` by a leaf. -/
theorem put_word [ObPin] {w : E} {S : SState} {st' : MachineState} (h : EvS F cEv l m g st)
    (hv : EventAt st.data.dmem (g 46) (.put a w)) (hm : Match (cEv.envAt F.c.k g st.data) S st'.data)
    {ws : List Write} (hmem : S.mem = ws) (hws : writesWords ws (wsOf ws) = true) {o : Nat} (ho : o + 32 ≤ 2456)
    (i0 : (⟨0, o + 8, 8, .load 14 8 8⟩ : Write) ∈ ws) (i1 : (⟨0, o + 16, 8, .load 14 16 8⟩ : Write) ∈ ws)
    (i2 : (⟨0, o + 24, 8, .load 14 24 8⟩ : Write) ∈ ws) :
    WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 o) w := by
  obtain ⟨-, -, v8, v16, v24⟩ := id hv
  obtain ⟨lo, hi, -, -, w160, w36, -⟩ := h.skips
  obtain ⟨-, -, hld⟩ := h.read w160 w36
  have hR := regions_of h.base (C := cEv) (rest := [outR, (46, 32)]) rfl
  have h0 : (cEv.envAt F.c.k g st.data).regions[0]? = some (F.c.R - 8#64, 2456) := by
    show (cEv.regions g)[0]? = _
    rw [hR]
    rfl
  have one : ∀ {o' x : Nat} {L : UInt64}, o' + 16 ≤ 2456 → (⟨0, o' + 8, 8, .load 14 x 8⟩ : Write) ∈ ws →
      WordAt st.data.dmem (g 46 + BitVec.ofNat 64 x) 8 L.toNat →
      WordAt st'.data.dmem (F.c.R + BitVec.ofNat 64 o') 8 L.toNat := fun {o' x L} ho' hin hx ↦
    frame_written hm h0 hmem hws hin (by omega) (hld hx) L.toNat_lt (L.toNat_lt.trans_eq (by norm_num))
  refine ⟨one (by omega) i0 v8, ?_, ?_⟩
  · rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact one (by omega) i1 v16
  · rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact one (by omega) i2 v24

/-- The two leaves of a store to a cell not skipped: the word at the frame's `448` and `704`. -/
theorem put_words [ObPin] {w : E} {st' : MachineState} (h : EvS F cEv l m g st) (hv : EventAt st.data.dmem (g 46) (.put a w))
    {S : SState} (hS : S = wEv.S0 ∨ S = wEv.S2) (hm : Match (cEv.envAt F.c.k g st.data) S st'.data) :
    WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 448) w ∧ WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 704) w := by
  have hmem : S.mem = [⟨0, 464, 8, .load 14 16 8⟩, ⟨0, 456, 8, .load 14 8 8⟩, ⟨0, 472, 8, .load 14 24 8⟩,
      ⟨0, 720, 8, .load 14 16 8⟩, ⟨0, 712, 8, .load 14 8 8⟩, ⟨0, 728, 8, .load 14 24 8⟩] := by
    rcases hS with rfl | rfl
    · obtain ⟨-, -, -, -, -, -, hx, -⟩ := wEv_f0
      exact hx
    · obtain ⟨-, -, -, -, -, -, -, -, -, hx, -⟩ := wEv_f2
      exact hx
  exact ⟨put_word h hv hm hmem (by decide) (o := 448) (by decide) (by decide) (by decide) (by decide),
    put_word h hv hm hmem (by decide) (o := 704) (by decide) (by decide) (by decide) (by decide)⟩

/-- **`Put a w`** at its read: skipped, the next event (`kL`); past `used`, `Mem::grow`'s block (`kG`); or the cell's
page's slot (`kP`). -/
theorem readP_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) {w : E} (h : EvS F cEv (.put a w :: l) m g st)
    (hv : EventAt st.data.dmem (g 46) (.put a w)) (hr : EvReg F.c (l.length + 1) (g 46) st.data)
    (h13 : reg st.data .r13 = g 46 + 8#64) {R : MachineState → Prop}
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m g' st' → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st')
    (kG : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evB 3406 3411) (.put a w :: l) m g' st' → m.used ≤ a →
      a < 2 ^ 32 → EvSkip F a false → reg st'.data .rbx = BitVec.ofNat 64 a →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 448) w → WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 704) w →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kP : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evPg 3120 .rax) (.put a w :: l) m g' st' →
      a < m.used → a < 2 ^ 32 → EvSkip F a false → PgAt a g' → reg st'.data .rbx = BitVec.ofNat 64 a →
      reg st'.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a) →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 448) w → WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 704) w →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrs : cEv.rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  obtain ⟨lo, hi, hlo, hhi, w160, w36, hsk⟩ := h.skips
  obtain ⟨e160, e36, hld⟩ := h.read w160 w36
  obtain ⟨v0, v4, -⟩ := id hv
  have e0 := hld (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact v0)
  have e4 := hld (o := 4) v4
  have ha : a < 2 ^ 32 := (word4_lt v4).trans_eq (by norm_num)
  obtain ⟨g64, g66, hu, hpg, hcell⟩ := h.cell hL hrs evT_memW
  have t0 := cond_tag0 e0 (.inl rfl)
  -- the leaves of the other tags
  have d0 : ∀ {cs : List (SBool × Bool)} {S : SState} {sp : Stop},
      (SBool.cmp .eq .W32 (.bin .and .W32 (.load 14 0 4) (.load 14 0 4)) (.lit 0), false) ∈ cs →
      ∀ st', (Leaf.mk cs S sp).Holds (cEv.envAt F.c.k g st.data) F.c.k st' → Eventually (step1 Host.exe) R st' :=
    fun hin st' ⟨_, hc, _⟩ ↦ absurd ((mem_of_allOf hc hin).symm.trans t0) (by decide)
  have cur : ∀ {S : SState} {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) S st'.data →
      writesWithin S scrLim = true → S.reg .r13 = some (.reg .r13) → S.reg .r14 = some (.reg .r14) →
      EvCur F l.length st'.data := fun hm hw r13 r14 ↦ by
    unfold EvCur
    rw [show reg _ .r13 = reg st.data .r13 from hm.regs .r13 _ r13]
    exact h.leaf_reg hL hrs hm hw r14 (hr.cur h13)
  have toG : ∀ {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) wEv.S0 st'.data →
      st'.pc = Host.addrOf (F.c.k + 3406) → m.used ≤ a → EvSkip F a false → Eventually (step1 Host.exe) R st' :=
    fun {st'} hm hpc hle hs ↦ by
    obtain ⟨-, rbx, -, -, r13, r14, -, hw⟩ := wEv_f0
    obtain ⟨w1, w2⟩ := put_words h hv (.inl rfl) hm
    exact kG _ _ (h.toBlock hL hrs hm hw hpc wEv_0_3406.1 wEv_0_3406.2) hle ha hs ((hm.regs .rbx _ rbx).trans e4) w1 w2
      (cur hm hw r13 r14)
  have toP : ∀ {st' : MachineState}, Match (cEv.envAt F.c.k g st.data) wEv.S2 st'.data →
      st'.pc = Host.addrOf (F.c.k + 3120) → a < m.used → EvSkip F a false → Eventually (step1 Host.exe) R st' :=
    fun {st'} hm hpc hlt hs ↦ by
    obtain ⟨rax, rbx, rcx, -, rdi, -, -, r13, r14, -, hw⟩ := wEv_f2
    obtain ⟨w1, w2⟩ := put_words h hv (.inr rfl) hm
    have ed : (Sym.bin .shr .W32 (.load 14 4 4) (.lit 16)).eval (cEv.envAt F.c.k g st.data) =
        BitVec.ofNat 64 (a / pageCells) := by
      show BinOp.apply .shr .W32 ((Sym.load 14 4 4).eval _) (BitVec.ofNat 64 16) = _
      rw [e4, ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.shr16 ha]
    obtain ⟨h1, h2⟩ := h.toPage hL hrs evT_memW hm hw hpc (gs := wEv_σ2_3120) (by decide) wEv_2_3120.1 wEv_2_3120.2
      rfl rfl hlt (slot_eval rfl e4 ha) (hm.regs .rax _ rax) ((hm.regs .rdi _ rdi).trans ed)
    refine kP _ _ h1 hlt ha hs h2 ((hm.regs .rbx _ rbx).trans e4) ((hm.regs .rcx _ rcx).trans ?_) w1 w2
      (cur hm hw r13 r14)
    show UnOp.apply (.zext .W16) .W32 ((Sym.load 14 4 4).eval _) = _
    rw [e4]
  -- the tests
  have cL : ∀ {b : Bool}, _ → (a < lo ↔ b = true) := fun {b} hc ↦
    cond_lo (E := cEv.envAt F.c.k g st.data) (b := b) e160 e4 hlo ha hc
  have cH : ∀ {b : Bool}, _ → (a < hi ↔ b = true) := fun {b} hc ↦
    cond_hi (E := cEv.envAt F.c.k g st.data) (b := b) e36 e4 hhi ha hc
  have cU : ∀ {b : Bool}, _ → (m.used ≤ a ↔ b = true) := fun {b} hc ↦
    cond_used (E := cEv.envAt F.c.k g st.data) (b := b) (a := .var 64) g64 e4 hu (Nat.lt_trans ha (by norm_num)) hc
  have cP : ∀ {b : Bool}, _ → (a / pageCells < m.pages ↔ b = false) := fun {b} hc ↦
    cond_page (E := cEv.envAt F.c.k g st.data) (b := b) (a := .var 66) g66 e4 hpg ha hc
  have panic : m.pages ≤ a / pageCells → a < m.used → False := fun h1 h2 ↦ absurd (hcell a h2).1 (Nat.not_lt.mpr h1)
  have sLo : a < lo → EvSkip F a false := fun hlt ↦ by
    have hs := hsk a
    rwa [inRange_false (.inl hlt)] at hs
  have sHi : ¬ a < hi → EvSkip F a false := fun hge ↦ by
    have hs := hsk a
    rwa [inRange_false (.inr hge)] at hs
  refine At2.walkB hp h.at2 wEv (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial⟩)
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds),
      d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds),
      d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds),
      d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds),
      d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), d0 (by in_conds), trivial⟩
  · -- below the frame, past `used`
    exact toG hm hpc ((cU hc.1).mpr rfl) (sLo ((cL hc.2.1).mpr rfl))
  · exact (panic (Nat.not_lt.mp fun h' ↦ absurd ((cP hc.1).mp h') (by decide))
      (Nat.not_le.mp fun h' ↦ absurd ((cU hc.2.1).mp h') (by decide))).elim
  · -- below the frame, covered
    exact toP hm hpc (Nat.not_le.mp fun h' ↦ absurd ((cU hc.2.1).mp h') (by decide)) (sLo ((cL hc.2.2.1).mpr rfl))
  · -- in the frame: skipped
    obtain ⟨-, -, -, -, r13, r14, -, hw⟩ := wEv_f3
    have hs := hsk a
    rw [inRange_iff.mpr ⟨Nat.not_lt.mp fun h' ↦ absurd ((cL hc.2.1).mp h') (by decide), (cH hc.1).mpr rfl⟩] at hs
    refine kL _ _ ((h.toJoin hL hrs hm hw hpc wEv_3_3064.1 wEv_3_3064.2).step fun s' gs w' gj a1 a2 ↦ ?_)
      (cur hm hw r13 r14)
    exact replay_skip (hs s' gs w' gj a1 a2)
  · -- past the frame, past `used`
    exact toG hm hpc ((cU hc.1).mpr rfl) (sHi fun h' ↦ absurd ((cH hc.2.1).mp h') (by decide))
  · exact (panic (Nat.not_lt.mp fun h' ↦ absurd ((cP hc.1).mp h') (by decide))
      (Nat.not_le.mp fun h' ↦ absurd ((cU hc.2.1).mp h') (by decide))).elim
  · -- past the frame, covered
    exact toP hm hpc (Nat.not_le.mp fun h' ↦ absurd ((cU hc.2.1).mp h') (by decide))
      (sHi fun h' ↦ absurd ((cH hc.2.2.1).mp h') (by decide))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
