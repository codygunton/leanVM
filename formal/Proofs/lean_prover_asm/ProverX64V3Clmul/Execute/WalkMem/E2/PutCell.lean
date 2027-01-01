module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.E2.Store
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Look
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `walk::<Mem>`'s inlined `Machine::put` of one cell (x86-64)

`put_cell`: one copy of the inlined `Machine::put` (`execute.rs:688`, its directives `PutCode`,
its walks checked by `PutStates`' checks), from its lookup (the cell `a` below `used`) or from its
`Mem::grow` block (`a` at or past it), with the word `v` at the frame's slot `q`, reaches a stop,
the error exit with the error at the walk's result (`Mem::conflict`'s, or `Mem::spread`'s), or one
of the handler's continuations with the loop at the `Mem` the model's `put a v` gives (`PutSt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open ProverX64V3Clmul.Runtime (FailStop SpecAt)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE errBytes)
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverAsm.Model.Execute (maxCells Cell Fault)
open LeanVM.Parameters (E)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat} {hl : Bool}

/-! ## Helpers -/

omit [Host] in
/-- A leaf's condition that its list contains holds. -/
theorem cond_of [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (h : CondsOk env cs)
    {cb : SBool × Bool} (hc : cb ∈ cs) : cb.1.eval env = cb.2 :=
  mem_of_allOf h hc

omit [Host] in
/-- A register a leaf keeps (`keepsRegs`). -/
theorem keeps_reg [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {rs : List Reg64} (hk : keepsRegs rs S = true) {x : Reg64} (hx : x ∈ rs) :
    reg m' x = env.regs x := by
  simp only [keepsRegs, List.all_eq_true, beq_iff_eq] at hk
  exact hm.regs x _ (hk x hx)

omit [Host] in
/-- A register a lookup's leaf keeps (`keepsRegsM`), the `Mem` in `mr` at the walk's start. -/
theorem keeps_regM [Kraken.Labels] {m : MachineData} {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} {S : SState} {m' : MachineData} (hm : Match (c.env m ex ro ret) S m')
    {mr : Reg64} {rs : List Reg64} (hk : keepsRegsM mr rs S = true)
    (hmr : mr ∈ rs → reg m mr = c.ma) {x : Reg64} (hx : x ∈ rs) : reg m' x = reg m x := by
  have hb2 : (c.env m ex ro ret).regions[2]? = some (c.ma, memBytes) := rfl
  have := List.all_eq_true.mp hk x hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with h1 | ⟨rfl, h1⟩
  · exact hm.regs x _ h1
  · exact (hm.regs _ _ h1).trans (((eval_ptr hb2 0).trans (BitVec.add_zero _)).trans (hmr hx).symm)

omit [Host] in
/-- The locals kept with every byte the hint loop's are kept with any `hl`. -/
theorem KeepsLocals.of_true {m m' : MachineData} (h : KeepsLocals c true m m') :
    KeepsLocals c hl m m' := fun p hp ↦ h p (hp.imp_right (Or.imp_right fun h' ↦ ⟨rfl, h'.2⟩))

omit [Host] in
/-- **A frame byte off the calls' result at slot `eo`**: region `0`'s byte `o`, `8 ≤ o <
frameBytes`, not in `[eo + 8, eo + 112)`, is above `R` and off the result. -/
theorem frame_offAt (hnw : NoWrap (c.R - 8#64) frameBytes) {eo : Nat}
    (heo : eo + 112 ≤ frameBytes) {o : Nat} (h8 : 8 ≤ o) (hF : o < frameBytes)
    (hs : o < eo + 8 ∨ eo + 112 ≤ o) :
    InRange c.R walkFrame (c.R - 8#64 + BitVec.ofNat 64 o) ∧
      ¬ InRange (c.slot eo) errBytes (c.R - 8#64 + BitVec.ofNat 64 o) := by
  have e : c.R - 8#64 + BitVec.ofNat 64 o = c.slot (o - 8) + BitVec.ofNat 64 0 := by
    rw [c.slot_add]; congr 2; omega
  have hin : InRange (c.slot (o - 8)) 1 (c.R - 8#64 + BitVec.ofNat 64 o) := by
    rw [e]; exact SegWalk.inRange_of_lt _ (by decide)
  refine ⟨E3.slot_above hnw (by omega) (by decide) hin, fun h ↦ ?_⟩
  have h1 := slot_range hnw (o := eo) (n := errBytes) (by unfold errBytes; omega) (by decide) h
  have h2 := slot_range hnw (o := o - 8) (n := 1) (by omega) (by decide) hin
  have : errBytes = 104 := rfl
  omega

omit [Host] in
/-- **A frame byte off `144(%rsp)`'s result** (`frame_offAt`). -/
theorem frame_off (hnw : NoWrap (c.R - 8#64) frameBytes) {o : Nat} (h8 : 8 ≤ o)
    (hF : o < frameBytes) (hs : o < 152 ∨ 256 ≤ o) :
    InRange c.R walkFrame (c.R - 8#64 + BitVec.ofNat 64 o) ∧
      ¬ InRange (c.slot 144) errBytes (c.R - 8#64 + BitVec.ofNat 64 o) :=
  frame_offAt hnw (by decide) h8 hF hs

omit [Host] in
/-- A byte above `R` is a frame byte. -/
theorem frame_of_walk (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64}
    (hp : InRange c.R walkFrame p) : InRange (c.R - 8#64) frameBytes p := by
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  unfold NoWrap at hnw
  have hR8 : (c.R - 8#64).toNat + 8 = c.R.toNat := by
    have e : c.R - 8#64 + 8#64 = c.R := BitVec.sub_add_cancel _ _
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  rw [Runtime.inRange_iff (by omega)] at hp
  rw [Runtime.inRange_iff (by omega)]; omega

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- A lane of the cell against `e`. -/
theorem laneC_eval {o w : Nat} {e : Sym} {w' : Nat} (h : env.load 6 o 8 = BitVec.ofNat 64 w)
    (hw : w < 2 ^ 64) (he : e.eval env = BitVec.ofNat 64 w') (hw' : w' < 2 ^ 64) :
    (laneC o e).eval env = decide (w = w') := by
  show CmpOp.apply .eq .W64 (env.load 6 o 8) (e.eval env) = _
  rw [h, he]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro hq
    have := congrArg BitVec.toNat hq
    rwa [E1.toNat_ofNat_lt hw, E1.toNat_ofNat_lt hw'] at this
  · intro hq; rw [hq]

omit [Host] in
/-- **The `linked` flag's low byte against `1`**: whether the old state was `1`. -/
theorem lk_eval {n : Nat} (h : env.load 6 28 1 = BitVec.ofNat 64 n) (hn : n < 256) {so : Option Sym}
    (hs : lkSymOk so = true) {x : Sym} (hx : so = some x) :
    CmpOp.apply .eq .W8 (x.eval env) (BitVec.ofNat 64 1) = decide (n = 1) := by
  subst hx
  unfold lkSymOk at hs
  split at hs
  · rename_i y0 cnd heq
    cases Option.some.inj heq
    have hc : cnd = state1C := beq_iff_eq.mp hs
    subst hc
    have h1 := E3.Set.state_eval h hn (v := 1) (by decide)
    show (low .W8 (BinOp.apply .merge .W8 _ _) == low .W8 (BitVec.ofNat 64 1)) = _
    simp only [BinOp.apply, low, Width.bits, E3.Set.low8_replaceLow]
    rw [← h1]
    show (BitVec.setWidth 8 (if state1C.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) ==
      BitVec.setWidth 8 (BitVec.ofNat 64 1)) = state1C.eval env
    cases state1C.eval env <;> rfl
  · cases hs

end

/-- **A block the call hands out is none of the loop's other blocks**: a block of the `Mem`'s old
ones, or handed out (its bytes the runtime's, unmapped or the `Mem`'s old blocks'). -/
theorem fresh_other {s : LS} {m m1 m2 : MachineData} (H : Held c s m.dmem)
    (hk : Kept m.dmem m1.dmem) {S : Nat} {σ' : RtState} {b : Region}
    (hhd : b ∈ s.hm.blocks s.mem ∨
      Handed S s.σ σ' (InRegions (s.hm.blocks s.mem)) m1 m2 b.1 b.2) : b ∉ s.otherBlocks := by
  intro hbo
  have hbs : b ∈ s.blocks := by rw [LS.blocks_eq]; exact List.mem_append_right _ hbo
  have hpos := H.pos b hbs
  have hdisj := H.disj
  have hcross : ∀ r ∈ s.hm.blocks s.mem, Apart r.1 r.2 b.1 b.2 := by
    intro r hr
    have hP := hdisj.2
    unfold LS.regions at hP
    rw [LS.blocks_eq] at hP
    exact (List.pairwise_append.mp (List.pairwise_append.mp hP).2.1).2.2 r hr b hbo
  have hR : ∀ {r : Region}, r ∈ s.blocks → r ∈ s.regions c := fun hr ↦ List.mem_append_right _ hr
  rcases hhd with hm | hd
  · have := hcross b hm; unfold Apart at this; omega
  · have h0 := Hints.inRange_off0 (b := b.1) hpos
    rcases (SegWalk.handed_byte hd h0).1 with ho | hu | ⟨r, hr, hpr⟩
    · exact H.notOwned _ ⟨b, hR hbs, h0⟩ ho
    · exact KeccakGkr.not_isNone_of_isSome (hk _ ((H.live b hbs).2.1 0 hpos)) hu
    · exact not_inRange_of_apart (hcross r hr) (hdisj.1 r (hR (LS.mem_blocks.1 hr)))
        (hdisj.1 b (hR hbs)) hpr h0

/-- What a put keeps of the frame: the bytes above `R` but the calls' result at slot `eo`. -/
def FrameKeptAt (c : Ctx) (eo : Nat) (m1 m : MachineData) : Prop :=
  ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot eo) errBytes p → m.dmem.get? p = m1.dmem.get? p

/-- `FrameKeptAt` of `144(%rsp)`'s result. -/
abbrev FrameKept (c : Ctx) (m1 m : MachineData) : Prop := FrameKeptAt c 144 m1 m

omit [Host] in
/-- **A frame word kept**: the word at slot `o`, `o + 8 + n ≤ frameBytes`, off
`[eo, eo + 104)`. -/
theorem FrameKeptAt.wordAt (hnw : NoWrap (c.R - 8#64) frameBytes) {eo : Nat} {m1 m : MachineData}
    (h : FrameKeptAt c eo m1 m) {o n v : Nat} (hle : o + 8 + n ≤ frameBytes)
    (ho : o + n ≤ eo ∨ eo + 104 ≤ o) (hw : WordAt m1.dmem (c.slot o) n v)
    (heo : eo + 112 ≤ frameBytes := by decide) : WordAt m.dmem (c.slot o) n v := by
  have := wordAt_copy (d := m1.dmem) (d' := m.dmem) (a := c.slot o) (a' := c.slot o) (o := 0)
    (n := n) (v := v) (fun i hi ↦ by
      rw [Nat.zero_add, c.slot_add]
      exact h _ (frame_offAt hnw heo (by omega) (by omega) (by omega)).1
        (frame_offAt hnw heo (by omega) (by omega) (by omega)).2) (by rwa [BitVec.add_zero])
  rwa [BitVec.add_zero] at this

omit [Host] in
/-- **The word kept** at slot `q`, `eo + 104 ≤ q`. -/
theorem FrameKeptAt.wordE (hnw : NoWrap (c.R - 8#64) frameBytes) {eo : Nat} {m1 m : MachineData}
    (h : FrameKeptAt c eo m1 m) {q : Nat} (hq : eo + 104 ≤ q) (hq' : q + 32 ≤ frameBytes) {v : E}
    (hv : WordE m1.dmem (c.slot q) v) (heo : eo + 112 ≤ frameBytes := by decide) :
    WordE m.dmem (c.slot q) v := by
  have e : ∀ j, c.slot q + BitVec.ofNat 64 j = c.slot (q + j) := fun j ↦ by
    rw [c.slot_add, ← slot_eq c (q + j)]; congr 2; omega
  obtain ⟨h0, h8, h16⟩ := hv
  refine ⟨h.wordAt hnw (by omega) (by omega) h0 heo, ?_, ?_⟩
  · have := h.wordAt hnw (o := q + 8) (n := 8) (by omega) (by omega) (by rw [← e]; exact h8) heo
    rwa [← e] at this
  · have := h.wordAt hnw (o := q + 16) (n := 8) (by omega) (by omega) (by rw [← e]; exact h16) heo
    rwa [← e] at this

/-- **A handler's state around a put**, from the loop at `s0` at the handler's entry `m0` and the
put's start `m1`: at `m` the loop at `s` (`On`), a step from `m0`, the locals kept since `m0`, `s`
but for the `Mem`, the runtime and `TABLE` the entry's; the registers `rs` and the frame above `R`
but the calls' result's 104 bytes at slot `eo` as at `m1`. -/
structure PutSt (c : Ctx) (hl : Bool) (s0 : LS) (L : Nat) (m0 : MachineData)
    (rs : List Reg64) (m1 : MachineData) (s : LS) (m : MachineData) (eo : Nat := 144) : Prop where
  on0 : On c s0 L m0
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsLocals c hl m0 m
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  regs : ∀ x ∈ rs, reg m x = reg m1 x
  frame : FrameKeptAt c eo m1 m

/-- **Past a put** of `v` at cell `a`, the loop at `s` at the put's start `m1`: a failed allocation, or `put` failing and any stop (`FailStop`); the error
at the result at `tE` (the error exit 7658, or a block that frees what the handler holds before
it), its blocks new and none of the loop's, `put` failing; or
a continuation (`iN`, `iN2`) with the loop at `put`'s `Mem`, the registers `rm` the `Mem`'s, the
registers `rk` their values at `m1`, at `iN` the registers `ld` their frame slots' words. -/
def PutPostAt (c : Ctx) (k : Nat) (hl : Bool) (s0 : LS) (L : Nat) (m0 : MachineData) (P : PutCode)
    (eo tE : Nat) (m1 : MachineData) (s : LS) (a : Nat) (v : E) (st : MachineState) : Prop :=
  FailStop ((∃ f, s.mem.put a v = .error f) ∧ c.Wide) st ∨
  (st.pc = Host.addrOf (k + tE) ∧ KeepsLocals c hl m0 st.data ∧
    ∃ (s' : LS) (eb : List Region) (f : Fault), On c s' L st.data ∧ Step c s0 s' eb m0 st.data ∧
      ErrFor c st.data.dmem eb (SegWalk.faultTag f) ∧ (∀ b ∈ eb, b ∉ s'.blocks) ∧ s.mem.put a v = .error f ∧
      s'.ks = s0.ks ∧ s'.es = s0.es) ∨
  ((st.pc = Host.addrOf (k + P.iN) ∨ st.pc = Host.addrOf (k + P.iN2)) ∧
    ∃ s' : LS, PutSt c hl s0 L m0 P.rs m1 s' st.data eo ∧ s.mem.put a v = .ok s'.mem ∧
      (∀ x ∈ P.rm, reg st.data x = c.ma) ∧
      (∀ p ∈ P.rk, reg st.data p.1 = p.2.eval (c.env m1 [] [] 0)) ∧
      ((st.pc = Host.addrOf (k + P.iN) ∧ ∀ p ∈ P.ld, ∀ w : Nat,
        WordAt st.data.dmem (c.slot p.2) 8 w → reg st.data p.1 = BitVec.ofNat 64 w) ∨
        st.pc = Host.addrOf (k + P.iN2)))

/-- `PutPostAt` with the calls' result at `144(%rsp)`, the error at the error exit. -/
abbrev PutPost (c : Ctx) (k : Nat) (hl : Bool) (s0 : LS) (L : Nat) (m0 : MachineData) (P : PutCode)
    (m1 : MachineData) (s : LS) (a : Nat) (v : E) (st : MachineState) : Prop :=
  PutPostAt c k hl s0 L m0 P 144 7658 m1 s a v st

/-- **The frame past a put's error**, from its start `m1`: above `R`, off the calls' result
`eo(%rsp)` and the error tail's scratch `lim2`, as at `m1`. -/
def FrameOff (c : Ctx) (P : PutCode) (eo : Nat) (m1 : MachineData) (st : MachineState) : Prop :=
  ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot eo) errBytes p →
    ¬ limW (c.env m1 [] [] 0) P.lim2 p → st.data.dmem.get? p = m1.dmem.get? p

/-- **`PutPostAt` with the frame**: past a put by a direct tail (`direct`), the machine not at a
stop has the frame of its start off the result and `lim2` (`FrameOff`), which a handler that frees
blocks after the error reads. -/
def PutPostF (c : Ctx) (k : Nat) (hl : Bool) (s0 : LS) (L : Nat) (m0 : MachineData) (P : PutCode)
    (eo tE : Nat) (m1 : MachineData) (s : LS) (a : Nat) (v : E) (st : MachineState) : Prop :=
  PutPostAt c k hl s0 L m0 P eo tE m1 s a v st ∧
    (FailStop ((∃ f, s.mem.put a v = .error f) ∧ c.Wide) st ∨ (P.direct = true → FrameOff c P eo m1 st))

/-- A stop is `PutPostF`. -/
theorem PutPostF.stop {P : PutCode} {eo tE : Nat} {s0 s : LS} {m0 m1 : MachineData} {a : Nat}
    {v : E} {st : MachineState} (h : FailStop ((∃ f, s.mem.put a v = .error f) ∧ c.Wide) st) :
    PutPostF c k hl s0 L m0 P eo tE m1 s a v st :=
  ⟨.inl h, .inl h⟩

/-- `PutPostAt` of a put whose tails are not direct is `PutPostF`. -/
theorem PutPostF.of_nDirect {P : PutCode} {eo tE : Nat} {s0 s : LS} {m0 m1 : MachineData}
    {a : Nat} {v : E} {st : MachineState} (h : PutPostAt c k hl s0 L m0 P eo tE m1 s a v st)
    (hd : P.direct = false) : PutPostF c k hl s0 L m0 P eo tE m1 s a v st :=
  ⟨h, .inr fun h' ↦ absurd (h'.symm.trans hd) (by decide)⟩

/-- `PutPostF` depends on the loop's `Mem` only through its `put`. -/
theorem PutPostF.congr {P : PutCode} {eo tE : Nat} {s0 s s' : LS} {m0 m1 : MachineData} {a : Nat}
    {v : E} (he : s'.mem.put a v = s.mem.put a v) {st : MachineState}
    (h : PutPostF c k hl s0 L m0 P eo tE m1 s' a v st) :
    PutPostF c k hl s0 L m0 P eo tE m1 s a v st := by
  unfold PutPostF PutPostAt at h ⊢
  rw [he] at h
  exact h

/-! ## Moves between the cuts -/

/-- **A leaf that wrote nothing** and keeps the registers `rs'` keeps `PutSt`. -/
theorem PutSt.quiet {eo : Nat} {s0 s : LS} {m0 m1 m m' : MachineData} {rs rs' : List Reg64}
    (h : PutSt c hl s0 L m0 rs m1 s m eo) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    (hq : quietLeaf rs' S = true) (hsub : ∀ x ∈ rs, x ∈ rs') :
    PutSt c hl s0 L m0 rs m1 s m' eo ∧ ∀ x ∈ rs', reg m' x = reg m x := by
  have hq' := hq
  simp only [quietLeaf, Bool.and_eq_true, beq_iff_eq] at hq'
  obtain ⟨⟨hmem, hrsp⟩, hk⟩ := hq'
  obtain ⟨hd, -, -, hon⟩ := h.on.leaf_quiet hwf hm hmem hrsp
  have hreg : ∀ x ∈ rs', reg m' x = reg m x := fun x hx ↦ keeps_reg hm hk hx
  have hstep : Step c s s [] m m' :=
    Step.of_fixed h.on (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)
  exact ⟨⟨h.on0, hon, Step.trans h.on0 h.on h.step hstep, fun p hp ↦ by rw [hd]; exact h.keeps p hp,
    h.same, fun x hx ↦ (hreg x (hsub x hx)).trans (h.regs x hx),
    fun p hp hn ↦ by rw [hd]; exact h.frame p hp hn⟩, hreg⟩

/-- **A lookup's leaf that wrote nothing** (`quietLeafM`) keeps `PutSt`. -/
theorem PutSt.quietM {eo : Nat} {s0 s : LS} {m0 m1 m m' : MachineData} {rs rs' : List Reg64}
    {mr : Reg64} (h : PutSt c hl s0 L m0 rs m1 s m eo) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    (hq : quietLeafM mr rs' S = true) (hmr : mr ∈ rs' → reg m mr = c.ma) (hsub : ∀ x ∈ rs, x ∈ rs') :
    PutSt c hl s0 L m0 rs m1 s m' eo ∧ ∀ x ∈ rs', reg m' x = reg m x := by
  have hq' := hq
  simp only [quietLeafM, Bool.and_eq_true, beq_iff_eq] at hq'
  obtain ⟨⟨hmem, hrsp⟩, hk⟩ := hq'
  obtain ⟨hd, -, -, hon⟩ := h.on.leaf_quiet hwf hm hmem hrsp
  have hreg : ∀ x ∈ rs', reg m' x = reg m x := fun x hx ↦ keeps_regM hm hk hmr hx
  have hstep : Step c s s [] m m' :=
    Step.of_fixed h.on (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)
  exact ⟨⟨h.on0, hon, Step.trans h.on0 h.on h.step hstep, fun p hp ↦ by rw [hd]; exact h.keeps p hp,
    h.same, fun x hx ↦ (hreg x (hsub x hx)).trans (h.regs x hx),
    fun p hp hn ↦ by rw [hd]; exact h.frame p hp hn⟩, hreg⟩

/-- **A call on the `Mem` from a walk's leaf** (`On.memCall_leaf`), the callee's new `Mem` and
blocks given by its contract, whose stop is `Stp`. -/
theorem memCallE {s : LS} {m : MachineData} (h : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState} {st1 : MachineState}
    (hm1 : Match (c.env m ex ro ret) S st1.data) (hrsp1 : S.reg .rsp = some (.ptr 0 0))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {hl : Bool}
    (hok : frameFree hl ro lim = true) {l : Label} {i : Nat}
    (hpc : Stop.Ok (c.env m ex ro ret) k st1 (.call l i)) {P : Prop} {Stp : MachineState → Prop}
    {Q : MachineData → Prop} (hspec : SpecAt (Kraken.label! l) st1.data P Stp Q)
    (hP : rspOf st1.data = c.R - 8#64 → Kept m.dmem st1.data.dmem →
      SameOutside m.dmem st1.data.dmem (E3.LeafW c m ex ro ret lim) →
      (∀ p, E3.LeafW c m ex ro ret lim p → ¬ HeldReads c s p) →
      MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb st1.data → P)
    {Wc : BitVec 64 → Prop}
    {ret' : ProverAsm.Model.Execute.Mem GPow → List Region → MemHdrs → MachineData → Prop}
    (hQ : ∀ m', Q m' → ∃ x' eb,
      MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' Wc eb (ret' x' eb) st1.data m')
    (hWc : ∀ p, Wc p → InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {R : MachineState → Prop}
    (hstop : ∀ st, Stp st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) →
      ∀ (x' : ProverAsm.Model.Execute.Mem GPow) (eb : List Region) (σ' : RtState) (hm' : MemHdrs)
        (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
      Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } eb m st2.data →
      ret' x' eb hm' st2.data → (∀ b ∈ eb, b ∉ s.otherBlocks) →
      KeepsLocals c hl m st1.data → SavedRegs st1.data st2.data →
      (∀ p, InRange c.R walkFrame p → ¬ Wc p → st2.data.dmem.get? p = st1.data.dmem.get? p) →
      SameOutside m.dmem st1.data.dmem (E3.LeafW c m ex ro ret lim) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    have := eval_ptr hb0 0
    simpa using this
  have hdf : st1.data.df = false := hm1.df.trans h.df
  obtain ⟨hk, hs, hW, hkeep⟩ := h.leafW hwf hm1 hw hok
  have hpre := h.memCallPre hrsp hdf hk hs fun p hp ↦ ⟨(hW p hp).1, (hW p hp).2.1⟩
  refine hspec.leaf hpc (hP hrsp hk hs (fun p hp ↦ (hW p hp).2.1) hpre)
    (fun st2 hpc2 hrsp2 hQ2 ↦ ?_) hstop
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  obtain ⟨x', eb, hpost⟩ := hQ _ hQ2
  have hsv : SavedRegs st1.data st2.data := by
    obtain ⟨-, σ'', hm'', tb'', hrp, -⟩ := hpost
    exact hrp.1.savedRegs
  have hfresh : ∀ b ∈ eb, b ∉ s.otherBlocks := by
    obtain ⟨-, σ'', hm'', tb'', -, -, -, -, -, -, -, hhd, -, -⟩ := hpost
    exact fun b hb ↦ fresh_other h.held hk (hhd b (List.mem_append_right _ hb))
  obtain ⟨σ', hm', tb', hon, hstep, hret, hfr⟩ :=
    h.of_memCall hrsp hk hs hW hpost hWc hrsp2' babyBlocksPos
  exact cont st2 hpc2 x' eb σ' hm' tb' hon hstep hret hfresh hkeep hsv hfr hs

/-- **Back from a call on the `Mem`** that handed out no block: `PutSt` with the callee's state,
the registers `rs'` the leaf keeps (callee-saved) as at the walk's start. -/
theorem PutSt.of_call {eo : Nat} {s0 s : LS} {m0 m1 m : MachineData} {rs rs' : List Reg64}
    (h : PutSt c hl s0 L m0 rs m1 s m eo) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {S : SState} {st1 st2 : MachineData} (hm1 : Match (c.env m ex ro ret) S st1)
    (hk : keepsRegs rs' S = true) (hsub : ∀ x ∈ rs, x ∈ rs')
    (hcs : ∀ x ∈ rs', calleeSaved x = true) {s2 : LS} (hon : On c s2 L st2)
    (hstep : Step c s s2 [] m st2)
    (hsame : s2.r = s.r ∧ s2.ks = s.ks ∧ s2.es = s.es ∧ s2.rh = s.rh ∧ s2.hk = s.hk)
    (hkeep : KeepsLocals c hl m st1) (hsv : SavedRegs st1 st2) {Wc : BitVec 64 → Prop}
    (hfr : ∀ p, InRange c.R walkFrame p → ¬ Wc p → st2.dmem.get? p = st1.dmem.get? p)
    (hWc : ∀ p, Wc p → InRange (c.slot eo) errBytes p)
    (hs : SameOutside m.dmem st1.dmem (E3.LeafW c m ex ro ret [(0, 0, 8)]))
    (heo : eo + 112 ≤ frameBytes) (hff : frameFree hl [] [(0, eo + 8, eo + 112)] = true) :
    PutSt c hl s0 L m0 rs m1 s2 st2 eo ∧ ∀ x ∈ rs', reg st2 x = reg m x := by
  have hnw := h.on.frame_noWrap
  have hreg : ∀ x ∈ rs', reg st2 x = reg m x := fun x hx ↦
    (hsv.1 x (hcs x hx)).trans (keeps_reg hm1 hk hx)
  have hb0 : (c.env m [] [] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  -- A local byte is not one of the result's.
  have hloc : ∀ p, (slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) →
      ¬ InRange (c.slot eo) errBytes p := fun p hp hin ↦
    (h.on.spills_ok (ex := []) (ret := 0) (lim := [(0, eo + 8, eo + 112)]) (hl := hl) hff p
      (limW_of_slot hb0 hnw (o := eo) (n := errBytes) (by unfold errBytes; omega) (by decide)
        hin)).2 hp
  have hfr' : FrameKeptAt c eo m st2 := fun p hp hn ↦
    (hfr p hp fun hw ↦ hn (hWc p hw)).trans (hs p (E3.not_leafW_ret hnw hp))
  refine ⟨⟨h.on0, hon, Step.trans h.on0 h.on h.step hstep, fun p hp ↦ ?_,
    ⟨hsame.1.trans h.same.1, hsame.2.1.trans h.same.2.1, hsame.2.2.1.trans h.same.2.2.1,
      hsame.2.2.2.1.trans h.same.2.2.2.1, hsame.2.2.2.2.trans h.same.2.2.2.2⟩,
    fun x hx ↦ (hreg x (hsub x hx)).trans (h.regs x hx),
    fun p hp hn ↦ (hfr' p hp hn).trans (h.frame p hp hn)⟩, hreg⟩
  exact (hfr p (E3.local_above hnw hp) fun hw ↦ hloc p hp (hWc p hw)).trans
    ((hkeep p hp).trans (h.keeps p hp))

omit [Host] in
/-- `keepsRegsSv`, as propositions: each register of `rs` kept (none of `sv`'s), or one of `sv`'s
restored from its copy `y t`. -/
theorem keepsRegsSv_spec {P : PutCode} {y : Reg64 × Reg64 × Reg64 → Reg64} {rs : List Reg64}
    {S : SState} (h : keepsRegsSv P y rs S = true) {x : Reg64} (hx : x ∈ rs) :
    (P.svKey x = false ∧ S.reg x = some (.reg x)) ∨
      ∃ t ∈ P.sv, t.1 = x ∧ S.reg x = some (.reg (y t)) := by
  have := List.all_eq_true.mp h x hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true,
    decide_eq_true_eq] at this
  rcases this with ⟨h1, h2⟩ | ⟨t, ht, h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨t, ht, h1, h2⟩

omit [Host] in
theorem PutCode.svKey_of {P : PutCode} {t : Reg64 × Reg64 × Reg64} (ht : t ∈ P.sv) :
    P.svKey t.1 = true :=
  List.any_eq_true.mpr ⟨t, ht, decide_eq_true rfl⟩

/-- **Back from a call on the `Mem`, the return walk restoring the saved registers** (`sv`): the
call's leaf copies each of `sv`'s registers to its callee-saved copy `y t` and keeps the others
of `rs'` (callee-saved); the return walk's leaf (`quietLeafSv`) restores them. `PutSt` at the
return walk's leaf, the registers `rs'` as at the call's walk's start, there and (but `sv`'s) at
the return. -/
theorem PutSt.of_callSv {P : PutCode} {eo : Nat} {s0 s : LS} {m0 m1 m : MachineData}
    {rs rs' : List Reg64} (h : PutSt c hl s0 L m0 rs m1 s m eo) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} {S : SState} {st1 st2 : MachineData}
    (hm1 : Match (c.env m ex ro ret) S st1) (hk : keepsRegs rs' S = true)
    (hsub : ∀ x ∈ rs, x ∈ rs') (hcs : ∀ x ∈ rs', calleeSaved x = true ∨ P.svKey x = true)
    {y : Reg64 × Reg64 × Reg64 → Reg64} (hy : ∀ t ∈ P.sv, calleeSaved (y t) = true)
    (hsvd : savedOk P y S = true) {s2 : LS} (hon : On c s2 L st2)
    (hstep : Step c s s2 [] m st2)
    (hsame : s2.r = s.r ∧ s2.ks = s.ks ∧ s2.es = s.es ∧ s2.rh = s.rh ∧ s2.hk = s.hk)
    (hkeep : KeepsLocals c hl m st1) (hsv : SavedRegs st1 st2) {Wc : BitVec 64 → Prop}
    (hfr : ∀ p, InRange c.R walkFrame p → ¬ Wc p → st2.dmem.get? p = st1.dmem.get? p)
    (hWc : ∀ p, Wc p → InRange (c.slot eo) errBytes p)
    (hs : SameOutside m.dmem st1.dmem (E3.LeafW c m ex ro ret [(0, 0, 8)]))
    (heo : eo + 112 ≤ frameBytes) (hff : frameFree hl [] [(0, eo + 8, eo + 112)] = true)
    (hwf3 : (c.env st2 [] [] 0).WFRo) {S3 : SState} {st3 : MachineData}
    (hm3 : Match (c.env st2 [] [] 0) S3 st3) (hq : quietLeafSv P y rs' S3 = true) :
    PutSt c hl s0 L m0 rs m1 s2 st3 eo ∧ (∀ x ∈ rs', reg st3 x = reg m x) ∧
      ∀ x ∈ rs', P.svKey x = false → reg st2 x = reg m x := by
  -- The registers but `sv`'s: `of_call`, then the return walk's quiet leaf.
  have hN : ∀ {x : Reg64} {l : List Reg64}, x ∈ l.filter (fun x ↦ !P.svKey x) ↔
      x ∈ l ∧ P.svKey x = false := by
    intro x l; rw [List.mem_filter, Bool.not_eq_true']
  have hq' := hq
  simp only [quietLeafSv, Bool.and_eq_true] at hq'
  obtain ⟨⟨hmem, hrsp⟩, hkS⟩ := hq'
  have hkN : keepsRegs (rs'.filter fun x ↦ !P.svKey x) S = true := by
    simp only [keepsRegs, List.all_eq_true] at hk ⊢
    exact fun x hx ↦ hk x (hN.1 hx).1
  have hqN : quietLeaf (rs'.filter fun x ↦ !P.svKey x) S3 = true := by
    simp only [quietLeaf, Bool.and_eq_true, hmem, hrsp, and_self, true_and, keepsRegs,
      List.all_eq_true, beq_iff_eq]
    intro x hx
    rcases keepsRegsSv_spec hkS (hN.1 hx).1 with ⟨-, h1⟩ | ⟨t, ht, rfl, -⟩
    · exact h1
    · exact absurd (hN.1 hx).2 (by rw [PutCode.svKey_of ht]; decide)
  have h0 : PutSt c hl s0 L m0 (rs.filter fun x ↦ !P.svKey x) m1 s m eo :=
    ⟨h.on0, h.on, h.step, h.keeps, h.same, fun x hx ↦ h.regs x (hN.1 hx).1, h.frame⟩
  obtain ⟨hst2, hreg2⟩ := h0.of_call hm1 hkN (fun x hx ↦ hN.2 ⟨hsub x (hN.1 hx).1, (hN.1 hx).2⟩)
    (fun x hx ↦ (hcs x (hN.1 hx).1).resolve_right (by rw [(hN.1 hx).2]; decide)) hon hstep hsame
    hkeep hsv hfr hWc hs heo hff
  obtain ⟨hst3, hreg3⟩ := hst2.quiet hwf3 hm3 hqN fun x hx ↦
    hN.2 ⟨hsub x (hN.1 hx).1, (hN.1 hx).2⟩
  -- `sv`'s registers: copied to `y t` at the call, kept by the callee, restored.
  have hall : ∀ x ∈ rs', reg st3 x = reg m x := by
    intro x hx
    rcases keepsRegsSv_spec hkS hx with ⟨h1, -⟩ | ⟨t, ht, rfl, h1⟩
    · exact (hreg3 x (hN.2 ⟨hx, h1⟩)).trans (hreg2 x (hN.2 ⟨hx, h1⟩))
    · have hc : S.reg (y t) = some (.reg t.1) := by
        have := List.all_eq_true.mp hsvd t ht
        simpa using this
      exact (hm3.regs t.1 _ h1).trans ((hsv.1 (y t) (hy t ht)).trans (hm1.regs (y t) _ hc))
  exact ⟨⟨hst3.on0, hst3.on, hst3.step, hst3.keeps, hst3.same,
    fun x hx ↦ (hall x (hsub x hx)).trans (h.regs x hx), hst3.frame⟩, hall,
    fun x hx h1 ↦ hreg2 x (hN.2 ⟨hx, h1⟩)⟩

/-! ## The statement -/

/-- **One inlined put's walks from its lookup**, each run and checked: the lookup (`iL`);
`Mem::conflict`'s call (`iC`) and its return (`jC`); the error's staging (`iSt`) and exit (`iE`);
the store's cut (`iA`) to `Mem::spread`'s call or the continuation `iN`; `Mem::spread`'s return
(`jS`). -/
structure PutCore (P : PutCode) (hl : Bool) : Prop where
  wf : P.wf = true
  look : ∃ lv, run code jt [P.iA, P.iC] P.iL P.lookS = some lv ∧
    lv.all (lookLeafOk P) = true
  conf : ∃ S, run code jt [] P.iC putS0 = some [⟨[], S, .call memConflictLabel P.jC⟩] ∧
    errCallOk P hl P.q S = true
  confRet : ∃ lv, run code jt [P.iCok, P.iSt] P.jC putS0 = some lv ∧ lv.all (confRetOk P hl) = true
  after : ∃ lv, run code jt [P.iN] P.iA putS0 = some lv ∧ lv.all (afterLeafOk P hl) = true
  spreadRet : ∃ lv, run code jt [P.iE, P.iN2] P.jS putS0 = some lv ∧
    lv.all (spreadRetOk P hl) = true

/-- `.LBB484_1179`'s staging (`iSt` to `iE`): the error's bytes `9` on copied from `464(%rsp)` to
`752(%rsp)`. -/
abbrev StageWalk (P : PutCode) : Prop :=
  ∃ S, run code jt [P.iE] P.iSt putS0 = some [⟨[], S, .at P.iE⟩] ∧
    (copiesAt S.mem 0 760 95 472 = true ∧
      writesWithin S [(0, 760, 855)] = true ∧ frameFree true [] [(0, 760, 855)] = true ∧
      S.reg P.ra = some (.reg P.ra) ∧ S.reg P.rb = some (.reg P.rb) ∧ S.reg .rsp = some (.ptr 0 8))

/-- `.LBB484_1186`'s exit (`iE` to `7658`): the error written to the result. -/
abbrev ExitWalk (P : PutCode) : Prop :=
  ∃ S, run code jt [7658] P.iE putS0 = some [⟨[], S, .at 7658⟩] ∧
    ((∀ i < 8, findWrite 1 (0 + i) S.mem = some (.reg P.ra, i)) ∧
      findWrite 1 8 S.mem = some (.un .trunc .W8 (.reg P.rb), 0) ∧
      copiesAt S.mem 1 9 95 760 = true ∧ writesWithin S [(1, 0, 104)] = true ∧
      S.reg .rsp = some (.ptr 0 8))

/-- **The direct error tails** (`direct`): the walks from `Mem::conflict`'s and `Mem::spread`'s
returns, their errors' leaves at `tE` with the result copied (`exitLeafOkAt tE eo lim2`), their
`Ok` leaves under the `Ok` niche's condition. -/
abbrev DirectWalks (P : PutCode) : Prop :=
  (∃ lv, run code jt [P.iCok, P.iSt] P.jC putS0 = some lv ∧
      lv.all (exitLeafOkAt P.tE P.eo P.lim2) = true) ∧
    ∃ lv, run code jt [P.iE, P.iN2] P.jS putS0 = some lv ∧
      lv.all (exitLeafOkAt P.tE P.eo P.lim2) = true

/-- **The error tail**: `.LBB484_1179`'s and `.LBB484_1186`'s walks, or `E3/ErrExit`'s
(`eShape`, `iSt = 8094`, `iE = 8113`), both to the error exit (`tE = 7658`); or the direct tails
(`direct`, `iSt = iE = tE`). -/
def PutTail (P : PutCode) : Prop :=
  (P.direct = false ∧ P.eShape = false ∧ P.tE = 7658 ∧ StageWalk P ∧ ExitWalk P) ∨
    (P.direct = false ∧ P.eShape = true ∧ P.tE = 7658 ∧ P.iSt = 8094 ∧ P.iE = 8113) ∨
    (P.direct = true ∧ P.iSt = P.tE ∧ P.iE = P.tE ∧ DirectWalks P)

/-- **One inlined put's walks from its lookup**: the lookup (`iL`); `Mem::conflict`'s call (`iC`)
and its return (`jC`); the error's staging (`iSt`) and exit (`iE`); the store's cut (`iA`) to
`Mem::spread`'s call or the continuation `iN`; `Mem::spread`'s return (`jS`). -/
structure PutLookWalks (P : PutCode) (hl : Bool) : Prop extends PutCore P hl where
  dShape : P.eShape = false := by decide
  nDirect : P.direct = false := by decide
  tExit : P.tE = 7658 := by decide
  stage : StageWalk P
  exit : ExitWalk P

/-- **An op handler's put's walks from its lookup** (`eShape`): `PutCore`, the error tail
`E3/ErrExit`'s. -/
structure PutLookWalksE (P : PutCode) (hl : Bool) : Prop extends PutCore P hl where
  eShape : P.eShape = true
  iSt : P.iSt = 8094
  iE : P.iE = 8113
  nDirect : P.direct = false := by decide
  tExit : P.tE = 7658 := by decide

/-- **A put's walks from its lookup with direct error tails** (`direct`): `PutCore`, the tails
`DirectWalks`. -/
structure PutLookWalksD (P : PutCode) (hl : Bool) : Prop extends PutCore P hl where
  direct : P.direct = true
  iSt : P.iSt = P.tE
  iE : P.iE = P.tE
  tails : DirectWalks P

omit [Host] in
theorem PutLookWalks.tail {P : PutCode} {hl : Bool} (h : PutLookWalks P hl) : PutTail P :=
  .inl ⟨h.nDirect, h.dShape, h.tExit, h.stage, h.exit⟩

omit [Host] in
theorem PutLookWalksE.tail {P : PutCode} {hl : Bool} (h : PutLookWalksE P hl) : PutTail P :=
  .inr (.inl ⟨h.nDirect, h.eShape, h.tExit, h.iSt, h.iE⟩)

omit [Host] in
theorem PutLookWalksD.tail {P : PutCode} {hl : Bool} (h : PutLookWalksD P hl) : PutTail P :=
  .inr (.inr ⟨h.direct, h.iSt, h.iE, h.tails⟩)

/-- **`Mem::grow`'s walks**: its call (`iG`) and its return (`jG`) to the lookup. -/
structure PutGrowWalks (P : PutCode) (hl : Bool) : Prop where
  grow : ∃ S, run code jt [] P.iG putS0 = some [⟨[], S, .call memGrowLabel P.jG⟩] ∧
    growOk P hl S = true
  growRet : ∃ S, run code jt [P.iL] P.jG putS0 = some [⟨[], S, .at P.iL⟩] ∧
    quietLeafSv P (·.2.2) (P.rs ++ P.rl) S = true

/-- **One inlined put's walks**: those from its lookup (`PutLookWalks`), and `Mem::grow`'s call
(`iG`) and its return (`jG`) to the lookup. -/
structure PutWalks (P : PutCode) (hl : Bool) : Prop extends PutLookWalks P hl, PutGrowWalks P hl

/-- **One inlined put** (`PutCode` `P`, its walks `PutLookWalks`): from its lookup with the cell
`a` below `used`, or from its `Mem::grow` block with `a` at or past it (its walks `PutWalks`), the
machine at `m1` in `PutSt`
with the loop at `s`, `a` in `r` and `rr`, the `Mem` in `mr` (where the lookup takes it there,
`mrPre`), the word `v` at the frame's `q` and
the lookup's comparands its lanes, reaches `PutPost`. (`put_cell`, `E2/PutProof.lean`.) -/
def PutCellOk : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ c : Ctx, MemGrowSpec c.rt c.S → MemConflictSpec c.rt c.S →
    MemSpreadSpec c.rt c.S → ∀ (P : PutCode) (hl : Bool), PutLookWalks P hl →
    ∀ (s0 s : LS) (L : Nat) (m0 m1 : MachineData), PutSt c hl s0 L m0 P.rs m1 s m1 →
    ∀ (a : Nat) (v : E), a < maxCells → P.r.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a →
    P.rr.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a → (P.mrPre → reg m1 P.mr = c.ma) →
    WordE m1.dmem (c.slot P.q) v → WordE m1.dmem (c.slot P.qS) v →
    P.e0.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c0.lane.toNat →
    P.e8.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c1.lane.toNat →
    P.e16.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c2.lane.toNat →
    ∀ i, (i = P.iL ∧ a < s.mem.used) ∨ (i = P.iG ∧ s.mem.used ≤ a ∧ PutWalks P hl) →
    Eventually (step1 Host.exe) (PutPost c k hl s0 L m0 P m1 s a v) ⟨m1, Host.addrOf (k + i)⟩

/-- **One inlined put, either error tail** (`PutCode` `P`, its walks `PutCore`, its error tail
`PutTail`, `Mem::grow`'s `PutGrowWalks`): as `PutCellOk`, the error at `tE`, past a direct tail's
error the frame kept (`PutPostF`). (`put_cellG`; an op handler's copy, `PutLookWalksE`, uses it.) -/
def PutCellGOk : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ c : Ctx, MemGrowSpec c.rt c.S → MemConflictSpec c.rt c.S →
    MemSpreadSpec c.rt c.S → ∀ (P : PutCode) (hl : Bool), PutCore P hl → PutTail P →
    ∀ (s0 s : LS) (L : Nat) (m0 m1 : MachineData), PutSt c hl s0 L m0 P.rs m1 s m1 P.eo →
    ∀ (a : Nat) (v : E), a < maxCells → P.r.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a →
    P.rr.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a → (P.mrPre → reg m1 P.mr = c.ma) →
    WordE m1.dmem (c.slot P.q) v → WordE m1.dmem (c.slot P.qS) v →
    P.e0.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c0.lane.toNat →
    P.e8.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c1.lane.toNat →
    P.e16.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 v.c2.lane.toNat →
    ∀ i, (i = P.iL ∧ a < s.mem.used) ∨ (i = P.iG ∧ s.mem.used ≤ a ∧ PutGrowWalks P hl) →
    Eventually (step1 Host.exe) (PutPostF c k hl s0 L m0 P P.eo P.tE m1 s a v)
      ⟨m1, Host.addrOf (k + i)⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2
