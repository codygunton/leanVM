module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Cell
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Pure

/-!
# `Segment::spread` (x86-64): the store and its event

From a linked cell `p`'s place (`175`), `SegMem.store p v`:

- `store_step`: a written cell of another word gives the segment up (`134`), one of the same word is
  written again (`136`); any other takes `v`, written, on to the event (`204`) or, own, to `222`;
- `event_step`: room for the event (`grow_one` when full), then `Put { p, v }` pushed (`209`).

Both end at `136` (`AtNext`), the next cell, or at `222` (`AtLink`), R13 the state the cell had.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentSpread (code)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Links (OkAt)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn call_in)
open ProverX64V3Clmul.Execute.SegWalk.ReadK (walk_exp)
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (word_of_write)
open ProverX64V3Clmul.Execute.WalkMem.Spread (VecHdr.block_of_ne apart_sub trunc32_toNat word_kept
  add_one_toNat)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (word_eq)
open ProverAsm.Model.Segments (SegMem Event)
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The machine at the next cell** (`136`): the links after the `i`th left. -/
def AtNext [Host] (c : SCtx) (k : Nat) (s : SegMem GPow) (todo rest : List Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + 136) ∧ ∃ x th mh ps i, x.s = s ∧ rest = ps.drop (i + 1) ∧ i < ps.length ∧
    Elem c x th mh todo ps i st.data

/-- **The machine after a store** (`222`), R13 the cell's old state `z`. -/
def AtLink [Host] (c : SCtx) (k : Nat) (s : SegMem GPow) (todo rest : List Nat) (p : Nat)
    (z : CellState) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 222) ∧ ∃ x th mh ps i, x.s = s ∧ rest = ps.drop (i + 1) ∧
    In c x th mh todo ps i p st.data ∧ reg st.data .r13 = BitVec.ofNat 64 (stateCode z)

/-- The machine before the event (`204`). -/
def AtEvent [Host] (c : SCtx) (k : Nat) (s : SegMem GPow) (todo rest : List Nat) (p : Nat)
    (z : CellState) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 204) ∧ ∃ x th mh ps i, x.s = s ∧ rest = ps.drop (i + 1) ∧
    In c x th mh todo ps i p st.data ∧ reg st.data .r13 = BitVec.ofNat 64 (stateCode z)

end

public section

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- **A store by `slot`'s cell.** -/
theorem store_slot (s : SegMem GPow) (p : Nat) (v : E) : s.store p v =
    if (s.slot p).1.state = .written ∧ (s.slot p).1.word ≠ v then (false, (s.slot p).2.abandon)
    else ((s.slot p).1.state == .linked,
      let s2 := (s.slot p).2.setSlot p { (s.slot p).1 with word := v, state := .written }
      if !s.own p && (s.slot p).1.state != .written then s2.event (.put p v) else s2) := rfl

/-- A cell's state, loaded. -/
theorem eval_stS {z : CellState} (h : env.load 3 28 1 = BitVec.ofNat 64 (stateCode z)) :
    stS.eval env = BitVec.ofNat 64 (stateCode z) := by
  show UnOp.apply (.zext .W8) .W32 (env.load 3 28 1) = _
  rw [h]
  cases z <;> decide

theorem eval_zNw {z : CellState} (h : env.load 3 28 1 = BitVec.ofNat 64 (stateCode z)) :
    zNw.eval env = !decide (z = .written) := by
  show (!CmpOp.apply .eq .W8 (stS.eval env) (BitVec.ofNat 64 2)) = _
  rw [eval_stS h]
  cases z <;> decide

/-- Two loaded words differ. -/
theorem eval_neS {y z : Sym} {m n : Nat} (hy : y.eval env = BitVec.ofNat 64 m)
    (hz : z.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (neS y z).eval env = !decide (m = n) := by
  show (!CmpOp.apply .eq .W64 (y.eval env) (z.eval env)) = _
  rw [hy, hz, LoopEnv.eq_eval hm hn]

/-- **A cell's bytes after the store's writes** `W`: the word `v`, the count as it was, written. -/
theorem cell_written {S : SState} {st' : MachineData} {b0 : Bool} {o0 : Int} {ks : List Reg64}
    {vr : List (RegMm × List Sym)} {rv : List (Reg64 × Sym)} {W : List Write} {a vp : BitVec 64}
    {y : Cell} {v : E} (O : OkAt env b0 o0 ks vr rv W S st') (h3 : env.regions[3]? = some (a, 32))
    (h2 : env.base 2 = vp) (hv : WordE env.mem0 vp v) (hy : CellAt env.mem0 a y)
    (hW : W = wordW ∧ y.state = .written ∨ W = ⟨3, 28, 1, .lit 2⟩ :: wordW) :
    CellAt st'.dmem a { y with word := v, state := .written } := by
  have ld : ∀ o n, WordAt env.mem0 (vp + BitVec.ofNat 64 o) 8 n → n < 2 ^ 64 →
      ((Sym.load 2 o 8).eval env).toNat = n := fun o n h hn ↦ by
    rw [show (Sym.load 2 o 8).eval env = BitVec.ofNat 64 n from
      ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [h2]; exact h), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn]
  have w : ∀ o n, puts W 3 o (.load 2 o 8) = true → o + 8 ≤ 32 →
      WordAt env.mem0 (vp + BitVec.ofNat 64 o) 8 n → n < 2 ^ 64 →
      WordAt st'.dmem (a + BitVec.ofNat 64 o) 8 n := fun o n h1 h2 h h' ↦ by
    have := leaf_put O h3 h2 h1
    rwa [ld o n h h'] at this
  have pw : ∀ o ∈ [0, 8, 16], puts W 3 o (.load 2 o 8) = true := by
    rcases hW with ⟨rfl, -⟩ | rfl <;> decide
  have hw0 := w 0 v.c0.lane.toNat (pw 0 (by simp)) (by decide) (by rw [add0]; exact hv.1)
    v.c0.lane.toNat_lt
  rw [add0] at hw0
  refine ⟨hw0, w 8 _ (pw 8 (by simp)) (by decide) hv.2.1 v.c1.lane.toNat_lt,
    w 16 _ (pw 16 (by simp)) (by decide) hv.2.2 v.c2.lane.toNat_lt,
    word_kept O.hm h3 (o := 24) (n := 4) (by decide) (fun w' hw' _ ↦ ?_) hy.count, ?_⟩
  · rw [O.mem] at hw'
    rcases hW with ⟨rfl, -⟩ | rfl <;>
      simp only [wordW, List.mem_cons, List.not_mem_nil, or_false] at hw' <;>
      rcases hw' with rfl | rfl | rfl | rfl <;> decide
  · rcases hW with ⟨rfl, hst⟩ | rfl
    · have := hy.state
      rw [hst] at this
      refine word_kept O.hm h3 (o := 28) (n := 1) (by decide) (fun w' hw' _ ↦ ?_) this
      rw [O.mem] at hw'
      simp only [wordW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> decide
    · exact word_of_write O.hm h3 (o := 28) (n := 1) (by decide) (v := .lit 2)
        (fun j hj ↦ by rw [O.mem]; obtain rfl : j = 0 := by omega
                       rfl) rfl (by show 2 < 256 ^ 1; decide)

end

variable [Host] {c : SCtx} {k : Nat} {s : SegMem GPow} {todo rest : List Nat} {p : Nat}

/-- **The conflict** (`134`): the segment gives up, the next cell. -/
theorem ab_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {x : St} {th mh : VecHdr} {ps : List Nat} {i : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 134)) (E : In c x th mh todo ps i p st.data) :
    Eventually c.E.tr (AtNext c k x.s.abandon todo (ps.drop (i + 1))) st := by
  let env := senv c.F c.sa c.vp st.data [] []
  have hwf : env.WFRo := E.inv.wf0 P
  have hin : OIn c.E env := P.env_in .nil
  have hm : Match env plainS st.data := match_body trivial E.rsp E.r14 trivial trivial trivial
  refine walk_exp hE hp ab_walk hwf hin (by simp [abE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  obtain ⟨hk, hs⟩ := leaf_mem hwf O
  have hs' : SameOutside st.data.dmem st1.data.dmem (InRange (c.sa + 264#64) 1) := fun q hq ↦
    hs q fun h ↦ hq (by
      rw [wb_one] at h
      dsimp only at h
      rwa [senv_base1] at h)
  have hB := E.inv.base P
  have hin : ∀ q, InRange (c.sa + 264#64) 1 q → InRange c.sa segBytes q := fun q hq ↦
    inRange_of_off (o := 264) (k := 1) hB.segNw (by decide) hq
  have h1 : st1.data.dmem.get? (c.sa + 264#64) = some 1 := by
    have := O.hm.mem 1 c.sa segBytes rfl 264 (by decide)
    rw [O.mem] at this
    rw [show c.sa + 264#64 = c.sa + BitVec.ofNat 64 264 from rfl, this]
    show some (Sym.byteOf (BitVec.ofNat 64 1) 0) = some 1
    rfl
  have I1 := E.inv.update P (h' := x.h) (s' := x.s.abandon) (tmp' := th.block 4 ++ mh.block 4) hk hs'
    (fun q hq ↦ .inr (.inr (.inl (hin q hq)))) (E.inv.held.abandon hk hs' h1) rfl (SegMem.abandon_ranges _) (fun _ h ↦ h)
    (List.Perm.refl _) (O.hm.df.trans E.inv.df)
  have keepF : ∀ j, j < frameBytes →
      st1.data.dmem.get? (c.F + BitVec.ofNat 64 j) = st.data.dmem.get? (c.F + BitVec.ofNat 64 j) :=
    fun j hj ↦ hs' _ fun h ↦ not_inRange_of_apart' P.frameNw hB.segNw hB.fs (Hints.inRange_off0 hj)
      (hin _ h)
  have keepT : ∀ q, InRegions (th.block 4 ++ mh.block 4) q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hs' _ fun h ↦
    (E.inv.off P (.inr hq)).2.2 (.inl ⟨_, List.mem_cons_self, hin _ h⟩)
  have kw : ∀ o n, o + 8 ≤ frameBytes → fw c st.data.dmem o n → fw c st1.data.dmem o n :=
    fun o n h1 h ↦ fw_agree (fun j _ h4 ↦ keepF j (by omega)) h
  refine .done _ ⟨hpc1, _, th, mh, ps, i, rfl, rfl, E.lt, I1, by rw [O.rsp, senv_base0]; rfl,
    by rw [O.r14 rfl]; exact senv_base1, E.fix.agree fun j hj _ ↦ keepF j hj,
    E.stack.keep (fun o n ho h ↦ kw o n (by unfold frameBytes; omega) h) fun q ⟨b, hb, hq⟩ ↦
      keepT q ⟨b, List.mem_append_left _ hb, hq⟩,
    ⟨kw 8 _ (by decide) E.lp.1, kw 16 _ (by decide) E.lp.2⟩, kw 32 _ (by decide) E.mptr,
    kw 80 _ (by decide) E.mcap, E.mle, E.mlt, E.mvec.keep E.mle fun q ⟨b, hb, hq⟩ ↦
      keepT q ⟨b, List.mem_append_right _ hb, hq⟩,
    fun h ↦ (O.ks .r12 (by simp [passK])).trans (E.r12 h),
    fun h ↦ (O.ks .r15 (by simp [passK])).trans (E.r15 h), E.ile⟩

/-- **The store** (`175`): the model's `store`, its event yet to be recorded. -/
theorem store_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {st : MachineState}
    (h : AtCell c k s todo rest p st) :
    Eventually c.E.tr (fun st' ↦
      ((s.store p c.v).1 = false ∧ AtNext c k (s.store p c.v).2 todo rest st') ∨
      (∃ z, (s.store p c.v).1 = decide (z = .linked) ∧
        (AtLink c k (s.store p c.v).2 todo rest p z st' ∨
          ∃ s2 : SegMem GPow, s2.event (.put p c.v) = (s.store p c.v).2 ∧
            AtEvent c k s2 todo rest p z st'))) st := by
  obtain ⟨hpc, x, th, mh, ps, i, hx, rfl, E, hfl, hpl, hy⟩ := h
  set a := reg st.data .rax with ha
  set y := (s.slot p).1 with hyd
  obtain ⟨hO, hvO, hW⟩ := E.inv.place P hpl
  let env := senv c.F c.sa c.vp st.data [(a, 32)] []
  have hwf : env.WFRo := E.inv.wf1 P hO fun _ ↦ hvO
  have hin : OIn c.E env := P.env_in (.own (E.inv.placeE P hpl))
  have hb3 : env.base 3 = a := senv_base (r := 0) rfl
  have hr3 : env.regions[3]? = some (a, 32) := rfl
  have hfix := E.fix
  have hvp : (Sym.load 0 24 8).eval env = c.vp :=
    (fw_load senv_base0 (hfix (24, c.vp.toNat) (by simp [SCtx.fix]))).trans (ofNat_toNat _)
  have hm : Match env cellS st.data := match_body ⟨rfl, trivial⟩ E.rsp E.r14 ⟨by
      show a = env.base 3 + BitVec.ofInt 64 0
      rw [ofInt0, hb3], trivial⟩ ⟨by
      show (Sym.load 0 24 8).eval env = env.base 2 + BitVec.ofInt 64 0
      rw [ofInt0, hvp]; exact senv_base2.symm, trivial⟩ trivial
  have hv : WordE env.mem0 c.vp c.v := E.inv.v_word P
  have hst : env.load 3 28 1 = BitVec.ofNat 64 (stateCode y.state) :=
    LoopEnv.load_of_wordAt (o := 28) hb3 hy.state
  have hnw := eval_zNw hst
  have hown : zOwn.eval env = s.own p := flag_eq0 _ _ hfl
  have ly0 : (Sym.load 3 0 8).eval env = BitVec.ofNat 64 y.word.c0.lane.toNat :=
    LoopEnv.load_of_wordAt (o := 0) hb3 (by rw [add0]; exact hy.c0)
  have ly1 : (Sym.load 3 8 8).eval env = BitVec.ofNat 64 y.word.c1.lane.toNat :=
    LoopEnv.load_of_wordAt (o := 8) hb3 hy.c1
  have ly2 : (Sym.load 3 16 8).eval env = BitVec.ofNat 64 y.word.c2.lane.toNat :=
    LoopEnv.load_of_wordAt (o := 16) hb3 hy.c2
  have h0 : d0.eval env = !decide (y.word.c0.lane.toNat = c.v.c0.lane.toNat) :=
    eval_neS ly0 (fw_load senv_base0 (hfix (104, _) (by simp [SCtx.fix]))) y.word.c0.lane.toNat_lt
      c.v.c0.lane.toNat_lt
  have h1 : d1.eval env = !decide (y.word.c1.lane.toNat = c.v.c1.lane.toNat) :=
    eval_neS ly1 (fw_load senv_base0 (hfix (96, _) (by simp [SCtx.fix]))) y.word.c1.lane.toNat_lt
      c.v.c1.lane.toNat_lt
  have h2 : d2.eval env = !decide (y.word.c2.lane.toNat = c.v.c2.lane.toNat) :=
    eval_neS ly2 (fw_load senv_base0 (hfix (88, _) (by simp [SCtx.fix]))) y.word.c2.lane.toNat_lt
      c.v.c2.lane.toNat_lt
  have hks : ∀ r ∈ [Reg64.rbp, .r12, .r15], r ∈ elemK := fun r hr ↦ by
    simp at hr; rcases hr with rfl | rfl | rfl <;> simp [elemK]
  -- A leaf that writes the word.
  have wr : ∀ {S : SState} {st1 : MachineState} {rv : List (Reg64 × Sym)} {W : List Write},
      OkAt env true 8 elemK [] rv W S st1.data →
      (W = wordW ∧ y.state = .written ∨ W = ⟨3, 28, 1, .lit 2⟩ :: wordW) →
      ∃ x', x'.s = (s.slot p).2.setSlot p { y with word := c.v, state := .written } ∧
        In c x' th mh todo ps i p st1.data := by
    intro S st1 rv W O hWc
    obtain ⟨hk, hs⟩ := leaf_mem hwf O
    have hs' : SameOutside st.data.dmem st1.data.dmem (InRange a 32) := fun q hq ↦
      hs q fun ⟨w, hw, h⟩ ↦ hq (by
        have hw3 : w.r = 3 ∧ w.off + w.n ≤ 32 := by
          rcases hWc with ⟨rfl, -⟩ | rfl <;>
            simp only [wordW, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
            rcases hw with rfl | rfl | rfl | rfl <;> decide
        rw [hw3.1, hb3] at h
        exact inRange_of_off hO.2.1 hw3.2 h)
    obtain ⟨h', I1⟩ := E.inv.setCell P hpl hk hs'
      (cell_written O hr3 senv_base2 hv hy hWc) (O.hm.df.trans E.inv.df)
    obtain ⟨kF, kT⟩ := E.inv.cell_keeps P hpl hs'
    exact ⟨_, by rw [hx], E.step I1 (by rw [O.rsp, senv_base0]; rfl)
      (by rw [O.r14 rfl]; exact senv_base1) (fun r hr ↦ O.ks r (hks r hr)) kF kT⟩
  have conf : ∀ {S : SState} {st1 : MachineState}, OkAt env true 8 elemK [] [] [] S st1.data →
      st1.pc = Host.addrOf (k + 134) → y.state = .written → y.word ≠ c.v →
      Eventually c.E.tr (fun st' ↦ (s.store p c.v).1 = false ∧
        AtNext c k (s.store p c.v).2 todo (ps.drop (i + 1)) st') st1 := by
    intro S st1 O hpc1 hw hne
    have E1 : In c x th mh todo ps i p st1.data := E.same P (leaf_same hwf O) O.hm.df
      (by rw [O.rsp, senv_base0]; rfl) (by rw [O.r14 rfl]; exact senv_base1)
      fun r hr ↦ O.ks r (hks r hr)
    have hs : s.store p c.v = (false, x.s.abandon) := by
      rw [store_slot, hx, ite_eq_left ⟨hw, hne⟩]
    rw [hs]
    exact (ab_step P hE hp hpc1 E1).monoR fun _ h ↦ ⟨rfl, h⟩
  -- A store without a conflict.
  have ok : ¬ (y.state = .written ∧ y.word ≠ c.v) → s.store p c.v = (y.state == .linked,
      if !s.own p && y.state != .written then
        ((s.slot p).2.setSlot p { y with word := c.v, state := .written }).event (.put p c.v)
      else (s.slot p).2.setSlot p { y with word := c.v, state := .written }) := fun h ↦ by
    rw [store_slot, ite_eq_right h]
  have lk : (y.state == .linked) = decide (y.state = .linked) := by cases y.state <;> rfl
  refine walk_exp hE hp cell_walk hwf hin (by simp [cellE, confX, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      trivial⟩
  · -- Own, not written.
    have O := OkAt.of hm1 hS
    obtain ⟨c1, c2, -⟩ := hc
    dsimp only at c1 c2
    rw [hown] at c1
    rw [hnw] at c2
    have hz : y.state ≠ .written := by simpa using c2
    obtain ⟨x', hx', E1⟩ := wr O (.inr rfl)
    refine .done _ (.inr ⟨y.state, by rw [ok fun h ↦ hz h.1, lk], .inl ⟨hpc1, x', th, mh, ps, i, ?_,
      rfl, E1, (O.rv (.r13, stS) (by simp)).trans (eval_stS hst)⟩⟩)
    rw [ok fun h ↦ hz h.1, hx', c1]; rfl
  · -- Not own, not written.
    have O := OkAt.of hm1 hS
    obtain ⟨c1, c2, -⟩ := hc
    dsimp only at c1 c2
    rw [hown] at c1
    rw [hnw] at c2
    have hz : y.state ≠ .written := by simpa using c2
    obtain ⟨x', hx', E1⟩ := wr O (.inr rfl)
    refine .done _ (.inr ⟨y.state, by rw [ok fun h ↦ hz h.1, lk], .inr ⟨x'.s, ?_, hpc1, x', th, mh,
      ps, i, rfl, rfl, E1, (O.rv (.r13, stS) (by simp)).trans (eval_stS hst)⟩⟩)
    rw [ok fun h ↦ hz h.1, hx', c1, show (y.state != .written) = true by simpa using hz]; rfl
  · have O := OkAt.of hm1 hS
    obtain ⟨c1, c2, -⟩ := hc
    dsimp only at c1 c2
    rw [h0] at c1
    rw [hnw] at c2
    refine (conf O hpc1 (by simpa using c2) fun e ↦ ?_).monoR fun _ h ↦ .inl h
    rw [e] at c1; simp at c1
  · have O := OkAt.of hm1 hS
    obtain ⟨c1, -, c2, -⟩ := hc
    dsimp only at c1 c2
    rw [h1] at c1
    rw [hnw] at c2
    refine (conf O hpc1 (by simpa using c2) fun e ↦ ?_).monoR fun _ h ↦ .inl h
    rw [e] at c1; simp at c1
  · have O := OkAt.of hm1 hS
    obtain ⟨c1, -, -, c2, -⟩ := hc
    dsimp only at c1 c2
    rw [h2] at c1
    rw [hnw] at c2
    refine (conf O hpc1 (by simpa using c2) fun e ↦ ?_).monoR fun _ h ↦ .inl h
    rw [e] at c1; simp at c1
  · -- The same word.
    have O := OkAt.of hm1 hS
    obtain ⟨c3, c2, c1, c0, -⟩ := hc
    dsimp only at c0 c1 c2 c3
    rw [hnw] at c0
    rw [h0] at c1
    rw [h1] at c2
    rw [h2] at c3
    have hz : y.state = .written := by simpa using c0
    have he : y.word = c.v := word_eq (by simpa using c1) (by simpa using c2) (by simpa using c3)
    have hno : ¬ (y.state = .written ∧ y.word ≠ c.v) := fun h ↦ h.2 he
    obtain ⟨x', hx', E1⟩ := wr O (.inl ⟨rfl, hz⟩)
    refine .done _ (.inl ⟨by rw [ok hno, hz]; rfl, hpc1, x', th, mh, ps, i, ?_, rfl, E1.lt,
      E1.toElem⟩)
    rw [ok hno, hx', hz]; simp

/-! ## The event -/

/-- **The event's push** (`209`), its room there: RBX the events' length. -/
theorem push_event (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {x : St} {th mh : VecHdr} {ps : List Nat} {i : Nat}
    {z : CellState} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 209))
    (E : In c x th mh todo ps i p st.data)
    (hrbx : reg st.data .rbx = BitVec.ofNat 64 x.s.seg.events.size)
    (hlt : x.s.seg.events.size < x.h.x.events.cap.toNat)
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 (stateCode z)) :
    Eventually c.E.tr (AtLink c k (x.s.event (.put p c.v)) todo (ps.drop (i + 1)) p z)
      st := by
  set n := x.s.seg.events.size with hn
  have HF := E.inv.held.full
  have hB := E.inv.base P
  have hcap : x.h.x.events.cap ≠ 0 := fun h ↦ by rw [h] at hlt; simp at hlt
  have hblk : x.h.x.events.block 32 = [(x.h.x.events.ptr, 32 * x.h.x.events.cap.toNat)] :=
    VecHdr.block_of_ne hcap
  have hbm : (x.h.x.events.ptr, 32 * x.h.x.events.cap.toNat) ∈ x.h.blocks := by
    rw [blocks_eq, hblk]; exact List.mem_append_left _ (List.mem_singleton_self _)
  have hOb := E.inv.offBlk P hbm
  set e := x.h.x.events.ptr + BitVec.ofNat 64 (32 * n) with he
  have hle : 32 * n + 32 ≤ 32 * x.h.x.events.cap.toNat := by omega
  have hOe : Off c.F c.sa st.data.dmem e 32 := hOb.sub hle (by decide)
  have hve : Apart c.vp 24 e 32 :=
    apart_sub (E.inv.v_blk P (List.mem_append_left _ hbm)) hOb.2.1 hle (by decide)
  have hn64 : n + 1 < 2 ^ 64 := by have := x.h.x.events.cap.isLt; omega
  let env := senv c.F c.sa c.vp st.data [(e, 32)] []
  have hwf : env.WFRo := E.inv.wf1 P hOe fun _ ↦ hve
  have hin : OIn c.E env := P.env_in (.own fun j hj ↦ E.inv.blkE P hbm (inRange_of_off hOb.2.1 hle (Hints.inRange_off0 hj)))
  have hb3 : env.base 3 = e := senv_base (r := 0) rfl
  have hr3 : env.regions[3]? = some (e, 32) := rfl
  have hvp : (Sym.load 0 24 8).eval env = c.vp :=
    (fw_load senv_base0 (E.fix (24, c.vp.toNat) (by simp [SCtx.fix]))).trans (ofNat_toNat _)
  have hm : Match env eventS st.data := match_body ⟨rfl, trivial⟩ E.rsp E.r14 trivial ⟨by
      show eventA.eval env = env.base 3 + BitVec.ofInt 64 0
      rw [eventA, eval_mkAdd64, eval_mkBin, ofInt0, hb3,
        show (Sym.load 1 8 8).eval env = x.h.x.events.ptr from
          (LoopEnv.load_of_wordAt (o := 8) senv_base1 HF.seg.events.2.1).trans (ofNat_toNat _)]
      show _ + BinOp.apply .shl .W64 (reg st.data .rbx) (BitVec.ofNat 64 5) = _
      rw [hrbx, he]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, Nat.shiftLeft_eq]
      omega, by
      show (Sym.load 0 24 8).eval env = env.base 2 + BitVec.ofInt 64 0
      rw [ofInt0, hvp]; exact senv_base2.symm, trivial⟩ trivial
  refine walk_exp hE hp event_walk hwf hin (by simp [eventE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  obtain ⟨hk, hs⟩ := leaf_mem hwf O
  -- What the walk writes.
  have hs' : SameOutside st.data.dmem st1.data.dmem
      (fun q ↦ InRange (c.sa + 16#64) 8 q ∨ InRange e 32 q) := fun q hq ↦ hs q fun ⟨w, hw, h⟩ ↦ hq (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h
    · rw [senv_base1] at h; exact .inl h
    all_goals rw [hb3] at h; exact .inr (inRange_of_off hOe.2.1 (by decide) h))
  have h16 : ∀ q, InRange (c.sa + 16#64) 8 q → InRange c.sa segBytes q := fun q hq ↦
    inRange_of_off (o := 16) (k := 8) hB.segNw (by decide) hq
  have heb : ∀ q, InRange e 32 q → InRegions x.h.blocks q := fun q hq ↦
    ⟨_, hbm, inRange_of_off hOb.2.1 hle hq⟩
  have hv := E.inv.v_word P
  have ld : ∀ o m, WordAt st.data.dmem (c.vp + BitVec.ofNat 64 o) 8 m → m < 2 ^ 64 →
      ((Sym.load 2 o 8).eval env).toNat = m := fun o m h hm' ↦ by
    rw [show (Sym.load 2 o 8).eval env = BitVec.ofNat 64 m from
      LoopEnv.load_of_wordAt senv_base2 h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm']
  have hlen : WordAt st1.data.dmem (c.sa + 16#64) 8 (n + 1) := by
    have := leaf_put O (r := 1) (b := c.sa) (sz := segBytes) rfl (o := 16) (by decide)
      (v := .bin .add .W64 (.reg .rbx) (.lit 1)) rfl
    rwa [show (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval env =
      BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) by rw [← hrbx]; rfl,
      add_one_toNat hn64] at this
  have hevent : EventAt st1.data.dmem e (.put p c.v) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := word_of_write O.hm hr3 (o := 0) (n := 4) (by decide) (v := .lit 0)
        (fun j hj ↦ by rw [O.mem]; interval_cases j <;> rfl) (x := 0) rfl (by decide)
      rwa [add0] at this
    · refine word_of_write O.hm hr3 (o := 4) (n := 4) (by decide) (v := t32 .rbp)
        (fun j hj ↦ by rw [O.mem]; interval_cases j <;> rfl) ?_ (by have := E.p32; omega)
      show (UnOp.apply .trunc .W32 (reg st.data .rbp)).toNat = p
      rw [trunc32_toNat, E.rbp, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := E.p32; omega : p < 2 ^ 64), Nat.mod_eq_of_lt E.p32]
    · have := leaf_put O hr3 (o := 8) (by decide) (v := .load 2 0 8) rfl
      rwa [ld 0 _ (by rw [add0]; exact hv.1) c.v.c0.lane.toNat_lt] at this
    · have := leaf_put O hr3 (o := 16) (by decide) (v := .load 2 8 8) rfl
      rwa [ld 8 _ hv.2.1 c.v.c1.lane.toNat_lt] at this
    · have := leaf_put O hr3 (o := 24) (by decide) (v := .load 2 16 8) rfl
      rwa [ld 16 _ hv.2.2 c.v.c2.lane.toNat_lt] at this
  have I1 := E.inv.update P (h' := x.h) (s' := x.s.event (.put p c.v))
    (tmp' := th.block 4 ++ mh.block 4) hk hs'
    (fun q hq ↦ .inr (.inr (hq.elim (fun h ↦ .inl (h16 q h)) fun h ↦ .inr (.inl (heb q h)))))
    (E.inv.held.event hk hlt (fun q _ h1 h2 ↦ hs' q fun h ↦ h.elim h1 h2) hlen hevent) rfl (SegMem.event_ranges _ _)
    (fun _ h ↦ h) (List.Perm.refl _) (O.hm.df.trans E.inv.df)
  refine .done _ ⟨hpc1, _, th, mh, ps, i, rfl, rfl, E.step I1 (by rw [O.rsp, senv_base0]; rfl)
    (by rw [O.r14 rfl]; exact senv_base1) (fun r hr ↦ O.ks r (by
      simp at hr; rcases hr with rfl | rfl | rfl <;> simp [midK])) (fun j _ hj ↦ hs' _ fun h ↦ ?_)
      fun q hq ↦ hs' _ fun h ↦ ?_, (O.ks .r13 (by simp [midK])).trans hr13⟩
  · have hj' : InRange c.F frameBytes (c.F + BitVec.ofNat 64 j) := Hints.inRange_off0 hj
    rcases h with h | h
    · exact not_inRange_of_apart' P.frameNw hB.segNw hB.fs hj' (h16 _ h)
    · exact not_inRange_of_apart' P.frameNw hOe.2.1 hOe.2.2.1 hj' h
  · refine (E.inv.off P (.inr hq)).2.2 (E.inv.segW_foot ?_)
    exact h.elim (fun h ↦ .inl (h16 _ h)) fun h ↦ .inr (.inl (heb _ h))

/-- **The event** (`204`): its room, by `grow_one` when the `Vec` is full, then its push. -/
theorem event_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) (hG : GrowOneE c.E eventGrowOneSym 32 8 c.rt c.S)
    (hfit : ∀ {hd : VecHdr}, s.seg.events.size = hd.cap.toNat → AnyStop c.E ∨ ProverX64V3Clmul.Runtime.GrowFits 32 hd)
    {z : CellState} {st : MachineState} (h : AtEvent c k s todo rest p z st) :
    Eventually c.E.tr
      (fun st' ↦ AtLink c k (s.event (.put p c.v)) todo rest p z st' ∨ c.E.Stp st') st := by
  obtain ⟨hpc, x, th, mh, ps, i, rfl, rfl, E, hr13⟩ := h
  have HF := E.inv.held.full
  let env := senv c.F c.sa c.vp st.data [] [] (Host.addrOf (k + 209)).toBitVec
  have hwf : env.WFRo := E.inv.wf0 P
  have hin : OIn c.E env := P.env_in .nil
  have hm : Match env plainS st.data := match_body trivial E.rsp E.r14 trivial trivial trivial
  have hcap64 := x.h.x.events.cap.isLt
  have hsz : (Sym.load 1 16 8).eval env = BitVec.ofNat 64 x.s.seg.events.size :=
    LoopEnv.load_of_wordAt (o := 16) senv_base1 HF.seg.events.2.2.1
  have hcp : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 x.h.x.events.cap.toNat :=
    LoopEnv.load_of_wordAt (o := 0) senv_base1 (by rw [add0]; exact HF.seg.events.1)
  have hle := HF.seg.events.2.2.2
  have hroom := eval_neS hsz hcp (by omega) hcap64
  refine walk_exp hE hp ev_walk hwf hin ⟨trivial, rfl, trivial⟩ hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · -- Room.
    have O := OkAt.of hm1 hS
    have hc := hc.1
    dsimp only at hc
    rw [hroom] at hc
    have hne : x.s.seg.events.size ≠ x.h.x.events.cap.toNat := by simpa using hc
    exact (push_event P hE hp hpc1 (E.same P (leaf_same hwf O) O.hm.df
      (by rw [O.rsp, senv_base0]; rfl) (by rw [O.r14 rfl]; exact senv_base1) fun r hr ↦ O.ks r (by
        simp at hr; rcases hr with rfl | rfl | rfl <;> simp [midK]))
      ((O.rv (.rbx, .load 1 16 8) (by simp)).trans hsz) (by omega)
      ((O.ks .r13 (by simp [midK])).trans hr13)).monoR fun _ h ↦ .inl h
  -- Full: `grow_one`.
  have O := OkAt.of hm1 hS
  have hc := hc.1
  dsimp only at hc
  rw [hroom] at hc
  have hfull : x.s.seg.events.size = x.h.x.events.cap.toNat := by simpa using hc
  have h0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have I1 := E.inv.leafF P hwf h0 rfl O rfl E.inv.df
  have hrsp1 : rspOf st1.data = c.F := by rw [O.rsp, senv_base0]; exact ofInt0 _
  have hrdi1 : reg st1.data .rdi = c.sa + BitVec.ofNat 64 SegVec.events.off := by
    rw [O.rv (.rdi, .ptr 1 0) (by simp), show SegVec.events.off = 0 from rfl, add0]
    exact (ofInt0 _).trans senv_base1
  have hon := (I1.callPre P hrsp1).toSegOn
  have hthaw : Thaw c.E x.σ c.S st1.data fun q ↦ InRange (reg st1.data .rdi) 16 q ∨ InRegions (x.h.x.events.block 32) q :=
    hon.thaw (I1.segIn P hrsp1).frozen fun q hq ↦ hq.imp (fun hq ↦ inRange_of_off (o := 0) (k := 16) (E.inv.base P).segNw (by decide)
      (by rwa [hrdi1] at hq)) fun ⟨b, hb, hq⟩ ↦ ⟨b, by rw [blocks_eq]; exact List.mem_append_left _ hb, hq⟩
  refine call_in (env := env) hpc1 (hG x.σ x.h.x.events) ⟨hon.growOnePre .events (.of (I1.callPre P hrsp1).align hon.df) hrdi1, (I1.segIn P hrsp1).stk, fun d q hq ↦
      P.acc.seg.seg d q (inRange_of_off (o := 0) (k := 16) (E.inv.base P).segNw (by decide) (by rwa [hrdi1] at hq)), hthaw, hfit hfull⟩
    (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st' h' ↦ .done _ (.inr h')
  obtain ⟨x2, hx2, I2, hsv, ⟨y, hy, -, hylt⟩, hag⟩ := I1.segCall P hrsp1
    (hon.growOne_post .events hrdi1 hpost) (.refl _)
  have hks : ∀ r ∈ Reg64.rbx :: midK, reg st2.data r = reg st1.data r := fun r hr ↦ hsv r (by
    simp only [midK, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
  have E2 : In c x2 th mh todo ps i p st2.data := by
    refine E.step I2 (by rw [hrsp2, hrsp1]) ((hsv .r14 rfl).trans ((O.r14 rfl).trans senv_base1))
      (fun r hr ↦ ?_) (fun q h8 hq ↦ ?_) fun q hq ↦ ?_
    · have hr' : r ∈ midK := by simp at hr; rcases hr with rfl | rfl | rfl <;> simp [midK]
      exact (hks r (List.mem_cons_of_mem _ hr')).trans (O.ks r hr')
    · refine (hag _ (.inl (P.frame_above hrsp1 hq))).trans ?_
      rw [O.hm.mem 0 c.F frameBytes h0 q hq, memByte,
        ProverX64V3Clmul.Execute.WalkMem.Spread.findWrite_none fun w hw _ ↦ .inl ?_]
      · rfl
      · rw [O.mem, List.mem_singleton] at hw
        subst hw
        exact h8
    · exact (hag q (.inr hq)).trans (E.inv.leafF_blk P hwf h0 rfl O rfl hq)
  have hev : x2.h.x.events = y := by rw [hy]; rfl
  rw [← hx2]
  refine (push_event P hE hp hpc2 E2 ?_ ?_ ?_).monoR fun _ h ↦ .inl h
  · rw [hx2]
    exact (hks .rbx (by simp)).trans ((O.rv (.rbx, .load 1 16 8) (by simp)).trans hsz)
  · rw [hx2, hev]; exact hylt
  · exact (hks .r13 (by simp [midK])).trans ((O.ks .r13 (by simp [midK])).trans hr13)

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
