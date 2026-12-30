module

public import ProverX64V3Clmul.Execute.WalkMem.Kit
import ProverX64V3Clmul.Execute.WalkMem.ModelStreams
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.GrowRun
public import ProverX64V3Clmul.Execute.WalkMem.Run
public import ProverX64V3Clmul.Trace.Common
public import ProverAsm.Runtime.LibcWitness.Heap
public meta import ProverX64V3Clmul.Execute.WalkMem.Leaf
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s hint loop's body (x86-64)

`.LBB484_27` (directive 249): the `i`th hint of the pc's list, at `hp + 40 i`, and its stream's
index, at `sp + 4 i`; the index to its slot (`448`), the hint to `96`, the hint's name for
`m.hint` into the `Mem` (`744`, from the two lookup tables `.Lswitch.table…`), then the jump
through `.LJTI484_0` by the hint's tag. `top_step`: from `TopSt`, the hint's handler's entry in
`HintPre` (`Pieces.top`).

The walk's extra regions (`topEx`): `5` the hint (40 bytes), `6` its stream's index (4), `7` and
`8` the names' tables, `9` the jump table; all read-only. The tag (the hint's first `u32`) is
below 16 (`topBd`), which bounds the tables' indexed loads.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (maxSteps)
open ProverX64V3Clmul.Execute.Word (add64_eval ofNat_inj)

@[expose] public section

/-- `5 i` as the code forms it. -/
def topI5 : Sym := .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 4))

/-- The hint's address: the hints' pointer (slot `744`) plus `40 i`. -/
def topHintA : Sym := .bin .add .W64 (.load 0 752 8) (.bin .mul .W64 topI5 (.lit 8))

/-- The stream's index's address: the indices' pointer (slot `968`) plus `4 i`. -/
def topSidA : Sym := .bin .add .W64 (.load 0 976 8) (.bin .mul .W64 (.reg .rdx) (.lit 4))

/-- The extra regions' sizes. -/
def topSizes : List Nat := [40, 4, 16, 64, 64]

/-- The read-only regions. -/
def topRo : List Nat := [5, 6, 7, 8, 9]

/-- The label regions. -/
def topLabs : List (Label × Nat) := [(hintNamesLabel, 7), (hintNamesRelLabel, 8), (jtLabel 0, 9)]

/-- The tag's bound. -/
def topBd : List (Sym × Nat) := [(.load 5 0 4, 16)]

/-- The walk's state at the body. -/
def topS : SState :=
  handlerS topSizes topRo [(.rbp, .ptr 2 0)] [] [(topHintA, 5, 0), (topSidA, 6, 0)] topLabs topBd

end

set_option Elab.async false

sym_walk wTop := run ExecuteMem.code jt [] 249 topS

@[expose] public section

/-- The body's write ranges: the hint at slot `96`, the index at slot `448` (frame offsets `104`,
`456`), the hint's name in the `Mem` (`744`, `752`). -/
def topLim : List (Nat × Nat × Nat) := [(0, 104, 112), (0, 456, 464), (2, 744, 760)]

/-- The jump's target: the jump table's base plus its entry at the tag. -/
def topJmp : Sym :=
  .bin .add .W64 (.label (jtLabel 0)) (.un (.sext .W32) .W64 (.loadx 9 0 (.bin .mul .W64 (.load 5 0 4) (.lit 4)) 4))

/-- The hint's name's length, from the lengths' table by the tag. -/
def topNameLen : Sym := .un (.zext .W8) .W32 (.loadx 7 0 (.load 5 0 4) 1)

/-- The hint's name's pointer, from the offsets' table by the tag. -/
def topNamePtr : Sym :=
  .bin .add .W64 (.label hintNamesRelLabel)
    (.un (.sext .W32) .W64 (.loadx 8 0 (.bin .mul .W64 (.load 5 0 4) (.lit 4)) 4))

/-- **The body's leaf**: the jump by the tag; the writes (the hint to `96`, the name to the
`Mem`'s `744`, the index to `448`); R14 the hint, EBX its stream, EAX its tag, RBP the `Mem`. -/
theorem top_leaf : wTop.S0.mem = [⟨0, 104, 8, topHintA⟩, ⟨2, 752, 8, topNameLen⟩,
      ⟨2, 744, 8, topNamePtr⟩, ⟨0, 456, 8, .reg .rdx⟩] ∧
    wTop.S0.reg .r14 = some topHintA ∧ wTop.S0.reg .rbx = some (.load 6 0 4) ∧
    wTop.S0.reg .rax = some (.load 5 0 4) ∧ wTop.S0.reg .rbp = some (.ptr 2 0) ∧
    wTop.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The body's writes lie in `topLim`, which the spills allow. -/
theorem top_lim : writesWithin wTop.S0 topLim = true ∧ frameFree false topRo topLim = true := by
  decide +kernel

/-! ## Arithmetic -/

/-- `(i + 4 i) · 8 = 40 i`, as the code forms the hint's offset. -/
theorem i5_mul8 (i : Nat) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 i * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (40 * i) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  ring

/-- `i · 4` as `BitVec.ofNat`. -/
theorem mul4 (i : Nat) : BitVec.ofNat 64 i * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * i) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- The stream's index's address: `streams + 4 first + 4 i`. -/
theorem sid_addr (b : BitVec 64) (f i : Nat) :
    b + BitVec.ofNat 64 (4 * f) + BitVec.ofNat 64 (4 * i) = b + BitVec.ofNat 64 (4 * (f + i)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- **Two ranges that share no byte are apart**, neither wrapping. -/
theorem apart_of_forall {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ j < n, ¬ InRange b k (a + BitVec.ofNat 64 j)) : Apart a n b k := by
  unfold Apart
  unfold NoWrap at ha hb
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hab : a.toNat ≤ b.toNat
  · have hj := h (b.toNat - a.toNat) (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  · have hj := h 0 (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega

end

/-! ## The environment -/

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- The body's extra regions: the hint, its stream's index, the names' tables, the jump table. -/
def topEx (hp sp : BitVec 64) (i : Nat) : List Region :=
  [(hp + BitVec.ofNat 64 (40 * i), 40), (sp + BitVec.ofNat 64 (4 * i), 4),
    (addrOf hintNamesLabel, 16), (addrOf hintNamesRelLabel, 64), (addrOf (jtLabel 0), 64)]

theorem topEx_sizes (hp sp : BitVec 64) (i : Nat) : (topEx hp sp i).map (·.2) = topSizes := rfl

/-- An extra region's base. -/
theorem topEx_base (m : MachineData) {hp sp : BitVec 64} {i j : Nat} {r : Region}
    (h : (topEx hp sp i)[j]? = some r) :
    (c.env m (topEx hp sp i) topRo 0).base (5 + j) = r.1 := by
  refine Env.base_eq (n := r.2) ?_
  change (c.fixedRegs ++ topEx hp sp i)[5 + j]? = some (r.1, r.2)
  rw [List.getElem?_append_right (by simp [Ctx.fixedRegs]),
    show 5 + j - c.fixedRegs.length = j by simp [Ctx.fixedRegs], h]

/-- A load from a region whose bytes hold a word. -/
theorem load_of_wordAt {env : Env} {r o n v : Nat} {b : BitVec 64}
    (hb : env.base r = b) (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) :
    env.load r o n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, h.2]

omit [Host] in
/-- A word of `n` bytes is below `256 ^ n`. -/
theorem lt_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) : v < 256 ^ n := by
  rw [← h.2]; exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _

end

/-! ## The body -/

public section

variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- **The hint loop's body**: from `TopSt`, the hint's handler's entry (`Pieces.top`), given the
spills' frame law. -/
theorem top_step {W : Prop} (hpl : Placed ExecuteMem.code k) {s0 : LS} {i : Nat} {st : MachineState}
    (h : TopSt k c a L s0 i st) :
    Eventually (step1 Host.exe) (fun st ↦ HintSt k c a L s0 i st ∨ WStop W c a st) st := by
  obtain ⟨hpc, s, l, hp, sp, hi, pass, hl, hup, same, ptrs, hon, hit, w1016, w744, w968, hrdx,
    hrbp, acc⟩ := h
  -- The plan's facts at the pc, and the hint's.
  have hsh := hon.held.shared
  have hPA := c.K.shared_plan _ _ _ _ _ hsh
  obtain ⟨-, hat⟩ := hPA.atEntry s0.r.pc pass.pcLt
  rw [hl] at hat
  obtain ⟨-, -, hLA⟩ := hat
  obtain ⟨ptrs0, hhp, hsp⟩ := ptrs
  rw [← hhp] at hLA
  obtain ⟨htag, -, hmapH, hsid⟩ := hLA.hint i hi
  obtain ⟨hnwH, hrdH⟩ := c.K.shared_hints _ _ _ _ _ hsh s0.r.pc l hl i hi
  obtain ⟨hnwS, hrdS⟩ := c.K.shared_sids _ _ _ _ _ hsh s0.r.pc l hl i hi
  rw [← hhp] at hnwH hrdH
  have hspi : sp + BitVec.ofNat 64 (4 * i) =
      c.ph.streams + BitVec.ofNat 64 (4 * (c.ph.lfirst (c.ph.atv s0.r.pc - 1) + i)) := by
    rw [hsp, sid_addr]
  rw [← hspi] at hnwS hrdS hsid
  set h := l.hints[i].1 with hh
  set sid := l.hints[i].2 with hsidd
  have htag16 : hintTag h < 16 := hintTag_lt h
  have hlenLt : l.hints.length < 2 ^ 64 := by have := lt_of_wordAt w1016; simpa using this
  -- The environment.
  set ex := topEx hp sp i with hex
  set env := c.env st.data ex topRo 0 with henv
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  have hb5 : env.base 5 = hp + BitVec.ofNat 64 (40 * i) := topEx_base (j := 0) st.data rfl
  have hb6 : env.base 6 = sp + BitVec.ofNat 64 (4 * i) := topEx_base (j := 1) st.data rfl
  have hb9 : env.base 9 = addrOf (jtLabel 0) := topEx_base (j := 4) st.data rfl
  have hreadsOff : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → 0 < n →
      (∀ j < n, c.K.reads (b + BitVec.ofNat 64 j)) → ∀ r ∈ c.fixedRegs, Apart b n r.1 r.2 :=
    fun hnw hn hr r hrm ↦ apart_of_forall hnw (hon.fixed_noWrap hrm) hn
      (c.fixedRegs_pos r hrm)
      fun j hj hin ↦ hon.held.reads _ ⟨r, List.mem_append_left _ hrm, hin⟩ (hr j hj)
  have hroOff : ∀ q ∈ roData, ∀ r ∈ c.fixedRegs, Apart q.1 q.2 r.1 r.2 := fun q hq r hr ↦
    KeccakGkr.apart_symm (hon.held.ro r (List.mem_append_left _ hr) q hq)
  have hroMem : ∀ q ∈ roData, Mapped st.data.dmem q.1 q.2 ∧ NoWrap q.1 q.2 := fun q hq ↦
    ⟨(hon.held.roOk q hq).1, (hon.held.roOk q hq).2.1⟩
  have hq7 : (addrOf hintNamesLabel, 16) ∈ roData :=
    List.mem_append_left _ (List.mem_append_right _ (by simp))
  have hq8 : (addrOf hintNamesRelLabel, 64) ∈ roData :=
    List.mem_append_left _ (List.mem_append_right _ (by simp))
  have hq9 : (addrOf (jtLabel 0), 64) ∈ roData :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨0, by simp, rfl⟩))
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) (fun j j' e e' hne hro hj hj' ↦ ?_)
    · simp only [hex, topEx, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hmapH, hnwH⟩
      · exact ⟨hsid.1, hnwS⟩
      · exact hroMem _ hq7
      · exact hroMem _ hq8
      · exact hroMem _ hq9
    · simp only [hex, topEx, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact hreadsOff hnwH (by decide) hrdH r hr
      · exact hreadsOff hnwS (by decide) hrdS r hr
      · exact hroOff _ hq7 r hr
      · exact hroOff _ hq8 r hr
      · exact hroOff _ hq9 r hr
    · exfalso
      have hjl : j < 5 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [hex, topEx] using this
      have hjl' : j' < 5 := by
        have := (List.getElem?_eq_some_iff.mp hj').1; simpa [hex, topEx] using this
      rcases hro with hro | hro <;> apply hro <;> simp [topRo] <;> omega
  -- The words the walk loads.
  have hsl : ∀ o, c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := fun o ↦ by
    simpa using (c.slot_add o 0).symm
  have hslot : ∀ {o v : Nat}, WordAt st.data.dmem (c.slot o) 8 v →
      env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun {o _} hw ↦ load_of_wordAt hb0 (by rw [hsl o]; exact hw)
  have hTag : env.load 5 0 4 = BitVec.ofNat 64 (hintTag h) :=
    load_of_wordAt (o := 0) hb5 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact htag)
  have hSid : env.load 6 0 4 = BitVec.ofNat 64 sid := load_of_wordAt (o := 0) hb6 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hsid)
  have hHintA : topHintA.eval env = hp + BitVec.ofNat 64 (40 * i) := by
    show BinOp.apply .add .W64 (env.load 0 (744 + 8) 8)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rdx)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
    rw [hslot w744, show st.data.regs.get64 .rdx = reg st.data .rdx from rfl, hrdx]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [i5_mul8]
  have hSidA : topSidA.eval env = sp + BitVec.ofNat 64 (4 * i) := by
    show BinOp.apply .add .W64 (env.load 0 (968 + 8) 8)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 4)) = _
    rw [hslot w968, show st.data.regs.get64 .rdx = reg st.data .rdx from rfl, hrdx]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [mul4]
  have hptr2 : (Sym.ptr 2 0).eval env = c.ma := by
    have h := eval_ptr (env := env) (c.env_base_fixed st.data ex topRo 0 (j := 2) rfl) 0
    simp only [Nat.cast_zero] at h
    rw [h]; simp
  have hm : Match env topS st.data := by
    refine hon.handler_match (fun l hl ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun w hw ↦ by cases hw)
      (fun q hq ↦ ?_)
    · simp only [topLabs, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact topEx_base (j := 2) st.data rfl
      · exact topEx_base (j := 3) st.data rfl
      · exact topEx_base (j := 4) st.data rfl
    · simp only [topBd, List.mem_singleton] at hq
      subst hq
      show (env.load 5 0 4).toNat < 16
      rw [hTag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact htag16
    · simp only [List.mem_singleton] at hq
      subst hq
      show reg st.data .rbp = (Sym.ptr 2 0).eval env
      rw [hrbp, hptr2]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show topHintA.eval env = env.base 5 + BitVec.ofInt 64 0
        rw [hHintA, hb5]; simp
      · show topSidA.eval env = env.base 6 + BitVec.ofInt 64 0
        rw [hSidA, hb6]; simp
  obtain ⟨hmem, hr14, hrbx, hrax, hrbp', hrsp⟩ := top_leaf
  refine walk_then hpl wTop hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  obtain ⟨hon', hkeep, hstep⟩ := hon.leaf hwf hm' hrsp top_lim.1 top_lim.2
  have hnwF := hon.frame_noWrap
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameBytes) :=
    c.env_base_fixed st.data ex topRo 0 c.fixedRegs_frame
  have hr2 : env.regions[2]? = some (c.ma, memBytes) := c.env_base_fixed st.data ex topRo 0 rfl
  -- Bytes the body does not write keep their values.
  have hmF : NoWrap c.ma memBytes := hon.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  have hapFM : Apart (c.R - 8#64) frameBytes c.ma memBytes :=
    hon.fixed_apart (i := 0) (j := 2) (by decide) rfl rfl
  have hkeepSlot : ∀ {o : Nat}, o + 16 ≤ frameBytes → (o + 16 ≤ 104 ∨ 112 ≤ o + 8) →
      (o + 16 ≤ 456 ∨ 464 ≤ o + 8) → ∀ p, InRange (c.slot o) 8 p →
        st'.data.dmem.get? p = st.data.dmem.get? p := by
    intro o ho h1 h2 p hp
    have hpr := slot_range hnwF (o := o) (by omega) (by decide) hp
    refine hm'.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, hw1, hw2⟩ ↦ ?_
    rw [hmem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    unfold NoWrap at hnwF hmF
    unfold Apart at hapFM
    have hF : frameBytes = 2696 := rfl
    have hM : memBytes = 768 := rfl
    rcases hw with rfl | rfl | rfl | rfl <;> dsimp only at hb hw1 hw2
    · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, -⟩ := hb; omega
    · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, -⟩ := hb; omega
    · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, -⟩ := hb; omega
    · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, -⟩ := hb; omega
  -- The written words.
  have hwr : ∀ {o : Nat} {v : Sym}, (∀ j < 8, findWrite 0 (o + 8 + j) wTop.S0.mem = some (v, j)) →
      o + 16 ≤ frameBytes → WordAt st'.data.dmem (c.slot o) 8 (v.eval env).toNat := by
    intro o v hfw ho
    have hb := hm'.bytesAt_write hr0 (o := o + 8) (n := 8) (by omega) hfw
    rw [hsl o] at hb
    exact ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf hb
  have w448 : WordAt st'.data.dmem (c.slot 448) 8 i := by
    have := hwr (o := 448) (v := .reg .rdx) (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl)
      (by decide)
    rwa [show (Sym.reg .rdx).eval env = reg st.data .rdx from rfl, hrdx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at this
  have w96 : WordAt st'.data.dmem (c.slot 96) 8 (hp + BitVec.ofNat 64 (40 * i)).toNat := by
    have := hwr (o := 96) (v := topHintA) (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl)
      (by decide)
    rwa [hHintA] at this
  have hregs := hintsUpTo_regs hup
  have hiter : IterLocals c s.r.pc s.r.steps s.r.fp st'.data.dmem := by
    rw [hregs.1, hregs.2.1, hregs.2.2]; exact hit.keep hkeep
  -- Registers.
  have hreg : ∀ {r : Reg64} {v : Sym}, wTop.S0.reg r = some v → reg st'.data r = v.eval env :=
    fun h ↦ hm'.regs _ _ h
  -- The plan's facts at the new memory.
  have hsh' := hon'.held.shared
  have hPA' := c.K.shared_plan _ _ _ _ _ hsh'
  obtain ⟨-, hat'⟩ := hPA'.atEntry s0.r.pc pass.pcLt
  rw [hl] at hat'
  obtain ⟨-, -, hLA'⟩ := hat'
  rw [← hhp] at hLA'
  obtain ⟨htag', hfields', hmap', -⟩ := hLA'.hint i hi
  have hrefs' := c.K.shared_refs _ _ _ _ _ hsh' s0.r.pc l hl i hi
  rw [← hhp] at hrefs'
  -- The jump.
  obtain ⟨-, -, hent⟩ := hon.held.jt k hpl 0 (by decide)
  obtain ⟨v, hvw, hvt⟩ := hent (hintTag h) (by simpa [jtSize] using htag16)
  have hJ : topJmp.eval env = (Host.addrOf (k + jtTarget 0 (hintTag h))).toBitVec := by
    have hmul : (Sym.bin .mul .W64 (.load 5 0 4) (.lit 4)).eval env = BitVec.ofNat 64 (4 * hintTag h) := by
      show BinOp.apply .mul .W64 (env.load 5 0 4) (BitVec.ofNat 64 4) = _
      rw [hTag]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact mul4 _
    have hld : env.load 9 (0 + (BitVec.ofNat 64 (4 * hintTag h)).toNat) 4 = BitVec.ofNat 64 v.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
      exact load_of_wordAt hb9 hvw
    have hsx : UnOp.apply (.sext .W32) .W64 (BitVec.ofNat 64 v.toNat) = v.signExtend 64 := by
      show ext .W64 ((low .W32 (BitVec.ofNat 64 v.toNat)).signExtend 64) = _
      have : low .W32 (BitVec.ofNat 64 v.toNat) = v := by
        apply BitVec.eq_of_toNat_eq
        simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have := v.isLt
        omega
      rw [this, ext_W64]
    show BinOp.apply .add .W64 (Kraken.Labels.label! (jtLabel 0)).toBitVec
      (UnOp.apply (.sext .W32) .W64 (env.load 9 (0 + ((Sym.bin .mul .W64 (.load 5 0 4) (.lit 4)).eval env).toNat) 4)) = _
    rw [hmul, hld, hsx, add64_eval]
    exact hvt
  refine .done _ (.inl ⟨s, l, hp, sp, h, sid, hi, pass, hl, (Prod.eta _).symm, hup, same,
    ⟨ptrs0, hhp, hsp⟩, ⟨hon', hiter, ⟨w448, ?_, ?_, ?_⟩, ?_, w96, ?_, ?_,
      fun hs ↦ Nat.lt_of_lt_of_le ((pass.wf.streams s0.r.pc l hl).1 _ (List.getElem_mem hi) hs)
        (Nat.le_trans pass.streams.1 (Nat.le_of_eq (fold_streams hup).symm)), ?_, ?_,
      pass.wf.1 s0.r.pc l hl _ (List.getElem_mem hi), pass.wf.2 s0.r.pc l hl _ (List.getElem_mem hi),
      ⟨hfields', htag'⟩, hmap', ⟨hnwH, hrdH⟩,
      fun p hp' ↦ hrefs' p hp'⟩, acc.step hon hstep, ?_⟩)
  · exact wordAt_keep w1016 (hkeepSlot (by decide) (by decide) (by decide))
  · exact wordAt_keep w744 (hkeepSlot (by decide) (by decide) (by decide))
  · exact wordAt_keep w968 (hkeepSlot (by decide) (by decide) (by decide))
  · rw [hreg hr14, hHintA]
  · rw [hreg hrbx, show (Sym.load 6 0 4).eval env = env.load 6 0 4 from rfl, hSid,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := lt_of_wordAt hsid; omega)]
  · have := lt_of_wordAt hsid; omega
  · rw [hreg hrbp', hptr2]
  · rw [hreg hrax, show (Sym.load 5 0 4).eval env = env.load 5 0 4 from rfl, hTag,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [hpc']
    show Int64.ofBitVec (topJmp.eval env) = _
    rw [hJ, Int64.ofBitVec_toBitVec]

end

end ProverX64V3Clmul.Execute.WalkMem
