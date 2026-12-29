module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCellPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvHead
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCellDef

/-!
# The merge's events in `segments::run` (x86-64): from a leaf to the next cut

A walk's leaf between two cuts of the events writes scratch words of the frame only (`scrLim`). This module takes the
state over it once, for every cut:

- `EvFix`: what no event changes (the call, the pass, the output, the function's blocks);
- `EvM F A xb l m mo g st`: the state at cut `A` inside an event; `EvS F A l m g st`: with one memory;
- `EvM.toBlock`, `EvM.toJoin`: to a cut without a window (`evB`, `evJ`); `EvM.toWin`: to one with a window (`evT` of
  one);
- `PgAt`, `EvM.toPage`: to the page slot of a covered cell; `ClAt`, `EvM.toCell`: to the cell;
- `EvReg.next`, `EvReg.keep`: the loop's registers past the event and across a step.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Event)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (slot outBytes CellAt cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **What no event changes**: the call `c`, the iterator's end `it`, the pass (`s`, `t`, `yp`, `p`, `n`, the steps
`es'`), the output `j`, the function's blocks `own` and `end`'s `ab`. -/
structure EvFix [Host] where
  c : Ctx
  it : BitVec 64
  s : WalkState GPow
  t : WalkState GPow
  yp : WalkState GPow
  p : Prediction Arg
  n : Nat
  j : Nat
  es' : List ProverAsm.Model.Trace.Emit
  own : List Region
  ab : List Region

/-- **The state at cut `A`** inside an event (`EvMid`): the events `l` left on the model's memory `m`, the objects at
`mo`, an error's blocks `xb`; the template, output `j` at ghost `45`. -/
structure EvM [ObPin] [Host] (F : EvFix) (A : Cut2) (xb : List Region) (l : List Event) (m mo : Mem GPow)
    (g : Nat → BitVec 64) (st : MachineState) : Prop where
  base : BaseG F.c F.it g
  ev : ∃ bl σ tb, EvMid F.c A.i F.s F.t F.yp F.p F.n F.j F.es' bl F.own F.ab xb σ tb l m mo st
  at2 : At2 F.c.k F.c.m0 Serial.frameSize (Out F.c) NoH A (fun _ _ ↦ True) g st F.c.rel
  out : WordAt st.data.dmem (F.c.R + 176#64) 8 (g 45).toNat

/-- **The state at cut `A` with one memory** (`EvAt`): the events `l` left on memory `m`. -/
abbrev EvS [ObPin] [Host] (F : EvFix) (A : Cut2) (l : List Event) (m : Mem GPow) (g : Nat → BitVec 64)
    (st : MachineState) : Prop := EvM F A [] l m m g st

/-- Ghost `46` is cell `k`'s page's slot in the page table (ghost `65`). -/
def PgAt (k : Nat) (g : Nat → BitVec 64) : Prop := g 46 = g 65 + BitVec.ofNat 64 (8 * (k / pageCells))

/-- Ghost `46` is cell `k`: its page's address, at the page table's slot, and its place there. -/
def ClAt (k : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∃ pa : BitVec 64, WordAt d (g 65 + BitVec.ofNat 64 (8 * (k / pageCells))) 8 pa.toNat ∧
    g 46 = pa + BitVec.ofNat 64 (cellBytes * (k % pageCells))

end

public section

variable [Host]

/-! ## The loop's registers -/

/-- **Past the event at `a`**: the next one 32 bytes on. -/
theorem EvReg.next {c : Ctx} {K : Nat} {a : BitVec 64} {m : MachineData} (h : EvReg c (K + 1) a m) :
    EvReg c K (a + 32#64) m := by
  obtain ⟨o, e, N, h1, h2, h3, hK, rfl, h4⟩ := h
  refine ⟨o, e, N, h1, h2, h3, by omega, ?_, h4⟩
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
    show 32 * (N - (K + 1)) + 32 = 32 * (N - K) by omega]

/-- **The registers across a step** that keeps the frame's word `176`, the function's blocks and R14. -/
theorem EvReg.keep [ObPin] {F : EvFix} {A : Cut2} {xb : List Region} {l : List Event} {m mo : Mem GPow}
    {g : Nat → BitVec 64} {st : MachineState} (h : EvM F A xb l m mo g st) {K : Nat} {a : BitVec 64}
    {m1 m2 : MachineData} (hr : EvReg F.c K a m1)
    (hd : m1.dmem = st.data.dmem) (h176 : WordAt m2.dmem (F.c.R + 176#64) 8 (g 45).toNat)
    (ho : ∀ l : List Region, l ⊆ F.own ++ (F.ab ++ xb) → ∀ q, InRegions l q → m2.dmem.get? q = m1.dmem.get? q)
    (h14 : reg m2 .r14 = reg m1 .r14) : EvReg F.c K a m2 := by
  obtain ⟨o, e, N, h1, h2, h3, hK, ha, h4⟩ := hr
  obtain ⟨bl, σ, tb, hE⟩ := h.ev
  obtain ⟨_, gs, _, gj, ob, _, hO, -, -, -⟩ := hE.model
  have hj : F.j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain rfl : o = slot ob F.j := by
    rw [hd] at h1
    exact BitVec.eq_of_toNat_eq (h1.2.symm.trans hO.words.2.2.2.2.2)
  have e45 : g 45 = slot ob F.j := BitVec.eq_of_toNat_eq (h.out.2.symm.trans hO.words.2.2.2.2.2)
  have hw : ∀ {x v : Nat}, x + 8 ≤ 584 → WordAt m1.dmem (slot ob F.j + BitVec.ofNat 64 x) 8 v →
      WordAt m2.dmem (slot ob F.j + BitVec.ofNat 64 x) 8 v := fun {x _} hx hw ↦ WordAt.of_agree hw fun i hi ↦ by
    refine ho [(ob, outBytes * gs.length)] (fun r hr ↦ ?_) _ ⟨_, List.mem_singleton_self _, ?_⟩
    · rw [List.mem_singleton.mp hr]
      exact List.mem_append_left _ hO.blocks.1
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact slot_in hj (show x + i < outBytes by unfold outBytes; omega)
  exact ⟨slot ob F.j, e, N, by rw [← e45]; exact h176, hw (by decide) h2, hw (by decide) h3, hK, ha, h14.trans h4⟩

/-! ## A leaf -/

section
variable {F : EvFix} {A : Cut2} {xb : List Region} {l : List Event} {m mo : Mem GPow}
  {g : Nat → BitVec 64} {st st' : MachineState}
  {S : SState} {rest : List (Nat × Nat)}

/-- **What a leaf of scratch writes leaves**: the state at its memory (at the cut's directive), and the bytes off the
frame; the frame's words off the scratch ones; output `j`'s address. -/
theorem EvM.leaf [ObPin] (hL : Layout F.c) (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hm : Match (A.envAt F.c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) :
    (∃ bl σ tb, EvMid F.c A.i F.s F.t F.yp F.p F.n F.j F.es' bl F.own F.ab xb σ tb l m mo
      { st with data := { st.data with dmem := st'.data.dmem } }) ∧
    (∀ q, ¬ InRange (F.c.R - 8#64) 2456 q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
    FrameE F.c st.data.dmem st'.data.dmem ∧ WordAt st'.data.dmem (F.c.R + 176#64) 8 (g 45).toNat := by
  obtain ⟨bl, σ, tb, hE⟩ := h.ev
  have h0 : (A.regions g)[0]? = some (F.c.R - 8#64, 2456) := by
    rw [regions_of h.base hrs]
    rfl
  have hnw : NoWrap (F.c.R - 8#64) 2456 := hE.env.objs.1.1 (F.c.R - 8#64, 2456) (by simp)
  have hf := leaf_frame h.at2 h0 hnw hm hw
  exact ⟨⟨bl, σ, tb, hE.leaf hL h.at2 h0 hm hw⟩, leaf_off h.at2 h0 hnw hm hw, hf,
    hf.word h.out (by decide)⟩

/-- The function's blocks across a leaf of scratch writes. -/
theorem EvM.leaf_own [ObPin] (hL : Layout F.c) (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hm : Match (A.envAt F.c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) :
    ∀ l : List Region, l ⊆ F.own ++ (F.ab ++ xb) → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨-, hoff, -, -⟩ := h.leaf hL hrs hm hw
  obtain ⟨bl, σ, tb, hE⟩ := h.ev
  exact fun l hl q ⟨r, hr, hin⟩ ↦ hoff q fun hq ↦
    (hE.env.base.sofar.live_safe (hE.env.ownLive r (hl hr)).1 hin).2 (hE.env.base.sofar.frame_stack hq)

/-- **The loop's registers across a leaf** of scratch writes that keeps R14. -/
theorem EvM.leaf_reg [ObPin] (hL : Layout F.c) (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hm : Match (A.envAt F.c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true)
    (h14 : S.reg .r14 = some (.reg .r14)) {K : Nat} {a : BitVec 64} (hr : EvReg F.c K a st.data) :
    EvReg F.c K a st'.data :=
  hr.keep h rfl (h.leaf hL hrs hm hw).2.2.2 (h.leaf_own hL hrs hm hw) (hm.regs .r14 _ h14)

/-- **A leaf of scratch writes to a cut with one window** `w` of `sz` bytes: the window given at the leaf's memory. -/
theorem EvM.toWin [ObPin] (hL : Layout F.c) (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hm : Match (A.envAt F.c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) {i sz : Nat} {ro : List Nat}
    {al : List (Sym × Int)} (hpc : st'.pc = Host.addrOf (F.c.k + i)) {gs : List (Nat × Sym)}
    (hσ : ∀ q ∈ gs, 45 ≤ q.1) (hok : edgeOk2 gs A (evT i ro [(sz, al)]) 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered gs [] A (evT i ro [(sz, al)])) = true) {w : BitVec 64}
    (h45 : gOf gs (A.envAt F.c.k g st.data) 45 = g 45) (h46 : gOf gs (A.envAt F.c.k g st.data) 46 = w)
    (hW : WinW F.c st'.data.dmem (g 45) w sz)
    (hal : ∀ q ∈ al, q.1.eval ((evT i ro [(sz, al)]).envAt F.c.k (gOf gs (A.envAt F.c.k g st.data)) st'.data) =
      w + BitVec.ofInt 64 q.2) :
    EvM F (evT i ro [(sz, al)]) xb l m mo (gOf gs (A.envAt F.c.k g st.data)) st' := by
  obtain ⟨⟨bl, σ, tb, hE⟩, -, -, h176⟩ := h.leaf hL hrs hm hw
  have hg' : BaseG F.c F.it (gOf gs (A.envAt F.c.k g st.data)) := h.base.of_gOf hσ fun _ ↦ rfl
  have hRr : (evT i ro [(sz, al)]).regions (gOf gs (A.envAt F.c.k g st.data)) = _ :=
    regions_of hg' (C := evT i ro [(sz, al)]) (rest := [outR, (46, sz)]) rfl
  have hb14 : ((evT i ro [(sz, al)]).envAt F.c.k (gOf gs (A.envAt F.c.k g st.data)) st'.data).base 14 = w :=
    (Env.base_eq (n := sz) (show ((evT i ro [(sz, al)]).regions _)[14]? = _ by rw [hRr]; rfl)).trans h46
  have hA' : At2 F.c.k F.c.m0 Serial.frameSize (Out F.c) NoH (evT i ro [(sz, al)]) (fun _ _ ↦ True)
      (gOf gs (A.envAt F.c.k g st.data)) st' F.c.rel := by
    refine win_next_of (B := evT i ro [(sz, al)]) hL h.base h.at2 hm (rest := [(46, sz)])
      (al := al.map (fun q ↦ (q.1, 14, q.2)) ++ []) (bd := evAligned) rfl rfl rfl hpc hσ hok
      (fun x hx ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
        (fun _ h ↦ h) x (.inl hx)).elim .inl fun h ↦ False.elim h)
      (by rw [h45]; exact h176) (fresh_rw hg' (rest := [(46, sz)]) rfl (fun k hk ↦ ?_) (fun q hq ↦ ?_)
        fun x x' q q' hne h1 h2 ↦ ?_) (fun q hq ↦ ?_) (evAligned_ok hL hg' (by
          show ((evT i ro [(sz, al)]).regions _)[0]? = _
          rw [hRr]
          rfl)) trivial
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      show 14 ∈ Serial.baseBorn ++ [13 + 0, 13 + 1] ++ []
      decide
    · obtain rfl := List.mem_singleton.mp hq
      show WinW F.c st'.data.dmem _ (gOf gs (A.envAt F.c.k g st.data) 46) sz
      rw [h45, h46]
      exact hW
    · have a1 := (List.getElem?_eq_some_iff.mp h1).1
      have a2 := (List.getElem?_eq_some_iff.mp h2).1
      simp only [List.length_cons, List.length_nil] at a1 a2
      omega
    · rw [List.append_nil] at hq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
      dsimp only
      rw [hb14]
      exact hal q0 hq0
  exact ⟨hg', ⟨bl, σ, tb, hE.atPc rfl (base_of_at2 hA' rfl hL (hm.df.trans hE.env.base.df) hE.env.base.sofar)⟩, hA',
    by rw [h45]; exact h176⟩

/-- **A leaf of scratch writes to a cut without a window**, a join or a call's block, whose return site is `r`. -/
theorem EvM.toBlock [ObPin] (hL : Layout F.c) (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hm : Match (A.envAt F.c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) {i r : Nat}
    (hpc : st'.pc = Host.addrOf (F.c.k + i)) (hok : edgeOk2 [] A (evB i r) 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered [] [] A (evB i r)) = true) : EvM F (evB i r) xb l m mo g st' := by
  obtain ⟨⟨bl, σ, tb, hE⟩, -, -, h176⟩ := h.leaf hL hrs hm hw
  have hA' : At2 F.c.k F.c.m0 Serial.frameSize (Out F.c) NoH (evB i r) (fun _ _ ↦ True)
      (gOf [] (A.envAt F.c.k g st.data)) st' F.c.rel :=
    win_next_of (B := evB i r) hL h.base h.at2 hm (rest := []) (al := []) (bd := evAligned) rfl rfl rfl hpc
      (fun q hq ↦ absurd hq List.not_mem_nil) hok
      (fun x hx ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
        (fun _ h ↦ h) x (.inl hx)).elim .inl fun h ↦ False.elim h)
      h176 (fresh2_none (show 14 ≤ 14 from Nat.le_refl 14)) (fun q hq ↦ absurd hq List.not_mem_nil)
      (evAligned_ok hL h.base (by
        show ((evB i r).regions _)[0]? = _
        rw [regions_of (h.base.of_gOf (σ := []) (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl) (C := evB i r)
          (rest := [outR]) rfl]
        rfl)) trivial
  exact ⟨h.base, ⟨bl, σ, tb, hE.atPc rfl (base_of_at2 hA' rfl hL (hm.df.trans hE.env.base.df) hE.env.base.sofar)⟩,
    hA', h176⟩

/-- **A leaf of scratch writes to a cut without a window** (`evJ`). -/
theorem EvM.toJoin [ObPin] (hL : Layout F.c) (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hm : Match (A.envAt F.c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) {i : Nat}
    (hpc : st'.pc = Host.addrOf (F.c.k + i)) (hok : edgeOk2 [] A (evJ i) 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered [] [] A (evJ i)) = true) : EvM F (evJ i) xb l m mo g st' :=
  h.toBlock (r := 0) hL hrs hm hw hpc hok hcov

/-! ## A page's slot and a cell -/

/-- **The `Mem`'s words at a cut** (ghosts `64` to `66`) and a covered cell's windows. -/
theorem EvM.cell [ObPin] (hL : Layout F.c) (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hmw : ∀ w ∈ memW, w ∈ A.words) :
    g 64 = BitVec.ofNat 64 mo.used ∧ g 66 = BitVec.ofNat 64 mo.pages ∧ mo.used < 2 ^ 64 ∧ mo.pages < 2 ^ 64 ∧
      ∀ k < mo.used, k / pageCells < mo.pages ∧ ∃ pa : BitVec 64,
        WordAt st.data.dmem (g 65 + BitVec.ofNat 64 (8 * (k / pageCells))) 8 pa.toNat ∧
        WinW F.c st.data.dmem (g 45) (g 65 + BitVec.ofNat 64 (8 * (k / pageCells))) 8 ∧
        WinW F.c st.data.dmem (g 45) (pa + BitVec.ofNat 64 (cellBytes * (k % pageCells))) 32 ∧
        CellAt st.data.dmem (pa + BitVec.ofNat 64 (cellBytes * (k % pageCells))) (mo.cells k) := by
  obtain ⟨bl, σ, tb, hE⟩ := h.ev
  obtain ⟨hm0, rs, hbl, hM⟩ := hE.heldMem
  obtain ⟨h64, h65, h66⟩ := mem_words h.base h.at2 hrs hmw hM
  refine ⟨h64, h66, wordAt8_lt hM.full.mem.used, wordAt8_lt hM.full.mem.pages.len, fun k hk ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hE.cell hL hbl hM h.out hk
  rw [h65]
  exact ⟨a1, hm0.pg (k / pageCells), a3, a2, a4, a5⟩

/-- **A leaf of scratch writes to a covered cell's page's slot** (`evPg i b`): the base register holds the page table's
address, RDI the page's index. -/
theorem EvM.toPage [ObPin] (hL : Layout F.c) (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hmw : ∀ w ∈ memW, w ∈ A.words) (hm : Match (A.envAt F.c.k g st.data) S st'.data)
    (hw : writesWithin S scrLim = true) {i : Nat} {b : Reg64} (hpc : st'.pc = Host.addrOf (F.c.k + i))
    {gs : List (Nat × Sym)} (hσ : ∀ q ∈ gs, 45 ≤ q.1)
    (hok : edgeOk2 gs A (evPg i b) 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered gs [] A (evPg i b)) = true)
    (h45 : gOf gs (A.envAt F.c.k g st.data) 45 = g 45) (h65 : gOf gs (A.envAt F.c.k g st.data) 65 = g 65) {k : Nat}
    (hk : k < mo.used)
    (h46 : gOf gs (A.envAt F.c.k g st.data) 46 = g 65 + BitVec.ofNat 64 (8 * (k / pageCells)))
    (hb : reg st'.data b = g 65) (hdi : reg st'.data .rdi = BitVec.ofNat 64 (k / pageCells)) :
    EvM F (evPg i b) xb l m mo (gOf gs (A.envAt F.c.k g st.data)) st' ∧ PgAt k (gOf gs (A.envAt F.c.k g st.data)) := by
  obtain ⟨-, pa, -, hW, -, -⟩ := (h.cell hL hrs hmw).2.2.2.2 k hk
  have hkp : Kept st.data.dmem st'.data.dmem := hm.kept_ro h.at2.wf
  refine ⟨h.toWin hL hrs hm hw (i := i) (ro := [14]) (sz := 8)
    (al := [(.bin .add .W64 (.reg b) (.bin .mul .W64 (.reg .rdi) (.lit 8)), 0)]) hpc hσ hok hcov h45 h46
    (hW.kept hkp) fun q hq ↦ ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp hq
    show BinOp.apply .add .W64 (reg st'.data b) (BinOp.apply .mul .W64 (reg st'.data .rdi) (BitVec.ofNat 64 8)) = _
    rw [hb, hdi, Trace.mul_apply, Trace.add_apply, Nat.mul_comm, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero]
  · unfold PgAt
    rw [h46, h65]

/-- **A leaf of scratch writes to a covered cell** (`evCl i pg of`): the page register holds the page's address `pa`,
the offset register the cell's place in it. -/
theorem EvM.toCell [ObPin] (hL : Layout F.c) (h : EvM F A xb l m mo g st) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hmw : ∀ w ∈ memW, w ∈ A.words) (hm : Match (A.envAt F.c.k g st.data) S st'.data)
    (hw : writesWithin S scrLim = true) {i : Nat} {pg of : Reg64} (hpc : st'.pc = Host.addrOf (F.c.k + i))
    {gs : List (Nat × Sym)} (hσ : ∀ q ∈ gs, 45 ≤ q.1)
    (hok : edgeOk2 gs A (evCl i pg of) 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered gs [] A (evCl i pg of)) = true)
    (h45 : gOf gs (A.envAt F.c.k g st.data) 45 = g 45) (h65 : gOf gs (A.envAt F.c.k g st.data) 65 = g 65) {k : Nat}
    (hk : k < mo.used) {pa : BitVec 64}
    (hpa : WordAt st.data.dmem (g 65 + BitVec.ofNat 64 (8 * (k / pageCells))) 8 pa.toNat)
    (h46 : gOf gs (A.envAt F.c.k g st.data) 46 = pa + BitVec.ofNat 64 (cellBytes * (k % pageCells)))
    (hp : reg st'.data pg = pa) (ho : reg st'.data of = BitVec.ofNat 64 (cellBytes * (k % pageCells))) :
    EvM F (evCl i pg of) xb l m mo (gOf gs (A.envAt F.c.k g st.data)) st' ∧
      ClAt k (gOf gs (A.envAt F.c.k g st.data)) st'.data.dmem := by
  obtain ⟨-, hoff, -, -⟩ := h.leaf hL hrs hm hw
  obtain ⟨-, pa', hpa', hW, hC, -⟩ := (h.cell hL hrs hmw).2.2.2.2 k hk
  obtain rfl : pa' = pa := BitVec.eq_of_toNat_eq (hpa'.2.symm.trans hpa.2)
  have hkp : Kept st.data.dmem st'.data.dmem := hm.kept_ro h.at2.wf
  refine ⟨h.toWin hL hrs hm hw (i := i) (ro := []) (sz := 32)
    (al := [(.bin .add .W64 (.reg pg) (.reg of), 0), (.bin .add .W64 (.reg of) (.reg pg), 0)]) hpc hσ hok hcov h45 h46
    (hC.kept hkp) fun q hq ↦ ?_, pa', ?_, h46⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BinOp.apply .add .W64 (reg st'.data pg) (reg st'.data of) = _
      rw [hp, ho, Trace.add_apply, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    · show BinOp.apply .add .W64 (reg st'.data of) (reg st'.data pg) = _
      rw [hp, ho, Trace.add_apply, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.add_comm]
  · -- the slot is outer memory
    rw [h65]
    exact WordAt.of_agree hpa fun x hx ↦ hoff _ fun hs ↦ hW.ok.out x hx ⟨_, List.mem_cons_self, hs⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
