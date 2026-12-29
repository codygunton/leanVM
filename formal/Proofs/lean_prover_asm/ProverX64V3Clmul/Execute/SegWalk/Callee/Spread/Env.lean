module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Inv
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.States
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Pure
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Env

/-!
# `Segment::spread` (x86-64): the walks' environment and the frame

`senv F sa vp st rs ro`: the environment of a machine state `st` of `spread`'s body: region 0 the
frame (168 bytes at `F`), region 1 the segment, region 2 the word `v` (read-only), then `rs`.

- `Base`: the first three regions; `Off`: a further one, off them. `SInv.base`, `SInv.offReg`,
  `SInv.offTmp`: they hold in a run, for a page or a block of the segment's or of `spread`'s own.
- `senv_wf`, `match_body`: the environment is well formed, `bodyS`'s state describes the machine.
- `leaf_mem`: a leaf's memory changes in its writes only (`WB`).
- `fw c d o x`: the frame's word at `o` is `x`; `Fix`: the words the body keeps (`v`'s pointer and
  lanes, the pushed registers); `VecW`: a `Vec<u32>`'s elements.
- `SInv.v_word`, `SInv.ret_addr`: `v`'s word and the return address, as at the call.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome toNat_add_of_lt)
open ProverX64V3Clmul.Execute.Links (OkAt ok)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn)
open ProverX64V3Clmul.Execute.WalkMem.Spread (inRange_add word_kept word_written)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- The environment of `st` in `spread`'s body. -/
abbrev senv (F sa vp : BitVec 64) (st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((F, frameBytes) :: (sa, segBytes) :: (vp, 24) :: rs) (fun _ ↦ 0) ret with
    roRegions := 2 :: ro }

/-- The frame, the segment and `v`: data memory, not wrapping, apart. -/
structure Base (F sa vp : BitVec 64) (d : DataMem) : Prop where
  frame : Mapped d F frameBytes
  frameNw : NoWrap F frameBytes
  seg : Mapped d sa segBytes
  segNw : NoWrap sa segBytes
  v : Mapped d vp 24
  vNw : NoWrap vp 24
  fs : Apart F frameBytes sa segBytes
  fv : Apart F frameBytes vp 24
  sv : Apart sa segBytes vp 24

/-- A further region: mapped, not wrapping, apart from the frame and the segment. A writable one is
apart from `v` too (`senv_wf`). -/
def Off (F sa : BitVec 64) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d b n ∧ NoWrap b n ∧ Apart F frameBytes b n ∧ Apart sa segBytes b n

/-- **The frame, the segment and `v` are the run's bytes**, `v` to read. -/
structure EnvE (E : RunCfg) (F sa vp : BitVec 64) : Prop where
  frame : ∀ d q, InRange F frameBytes q → E.Rd d q ∧ E.Wr d q
  seg : ∀ d q, InRange sa segBytes q → E.Rd d q ∧ E.Wr d q
  v : ∀ d q, InRange vp 24 q → E.Rd d q

/-- **The further regions `rs` are the run's in `d`**, those of `ro` to read. -/
def SAcc (E : RunCfg) (d : DataMem) (ro : List Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → ∀ i < n,
    E.Rd d (b + BitVec.ofNat 64 i) ∧ (r + 3 ∉ ro → E.Wr d (b + BitVec.ofNat 64 i))

/-- A byte the writes `W` cover. -/
def WB (env : Env) (W : List Write) (p : BitVec 64) : Prop :=
  ∃ w ∈ W, InRange (env.base w.r + BitVec.ofNat 64 w.off) w.n p

/-- The writes `W` miss the frame's word at `o`. -/
def clear (W : List Write) (o : Nat) : Bool :=
  W.all fun w ↦ w.r != 0 || decide (w.off + w.n ≤ o) || decide (o + 8 ≤ w.off)

/-- The writes `W` put `v` in the word at `o` of region `r`. -/
def puts (W : List Write) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun i ↦ findWrite r (o + i) W == some (v, i)

/-- The writes `W` miss the frame's words the body keeps (`Fix`). -/
def clearFix (W : List Write) : Bool :=
  W.all fun w ↦ w.r != 0 || decide (w.off + w.n ≤ 24) ||
    (decide (32 ≤ w.off) && decide (w.off + w.n ≤ 88))

/-- The writes `W` are to the frame, below the return address. -/
def onFrame (W : List Write) : Bool := W.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 160)

/-- **The frame's word at `o`.** -/
def fw (c : SCtx) (d : DataMem) (o n : Nat) : Prop := WordAt d (c.F + BitVec.ofNat 64 o) 8 n

/-- The frame's words the body keeps: `v`'s pointer, its lanes, the pushed registers. -/
def SCtx.fix (c : SCtx) : List (Nat × Nat) :=
  [(24, c.vp.toNat), (88, c.v.c2.lane.toNat), (96, c.v.c1.lane.toNat), (104, c.v.c0.lane.toNat),
    (112, (reg c.m0 .rbx).toNat), (120, (reg c.m0 .r12).toNat), (128, (reg c.m0 .r13).toNat),
    (136, (reg c.m0 .r14).toNat), (144, (reg c.m0 .r15).toNat), (152, (reg c.m0 .rbp).toNat)]

/-- **The words the body keeps**, in memory. -/
def Fix (c : SCtx) (d : DataMem) : Prop := ∀ p ∈ c.fix, fw c d p.1 p.2

/-- **The `u32`s `l`** at `p`. -/
def VecW (d : DataMem) (p : BitVec 64) (l : List Nat) : Prop :=
  ∀ i (hi : i < l.length), WordAt d (p + BitVec.ofNat 64 (4 * i)) 4 l[i]

end

public section

theorem Base.kept {F sa vp : BitVec 64} {d d' : DataMem} (h : Base F sa vp d) (hk : Kept d d') :
    Base F sa vp d' :=
  ⟨fun i hi ↦ hk _ (h.frame i hi), h.frameNw, fun i hi ↦ hk _ (h.seg i hi), h.segNw,
    fun i hi ↦ hk _ (h.v i hi), h.vNw, h.fs, h.fv, h.sv⟩

theorem Off.kept {F sa b : BitVec 64} {n : Nat} {d d' : DataMem} (h : Off F sa d b n)
    (hk : Kept d d') : Off F sa d' b n :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2⟩

/-- **A part of a further region** is one. -/
theorem Off.sub {F sa b : BitVec 64} {n o k : Nat} {d : DataMem} (h : Off F sa d b n)
    (hk : o + k ≤ n) (hk0 : 0 < k) : Off F sa d (b + BitVec.ofNat 64 o) k := by
  obtain ⟨hm, hnw, h1, h2⟩ := h
  unfold NoWrap at hnw
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_of_lt (by omega)
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm (o + i) (by omega)
  · unfold NoWrap; omega
  all_goals unfold Apart at *; omega

/-- **The environment is well formed**: each further region `rs[i]` is `Off`; a writable one
(`i + 3 ∉ ro`) is apart from `v` and from the others. -/
theorem senv_wf {F sa vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} (hb : Base F sa vp st.dmem)
    (hrs : ∀ e ∈ rs, Off F sa st.dmem e.1 e.2)
    (hw : ∀ i (hi : i < rs.length), i + 3 ∉ ro → Apart vp 24 rs[i].1 rs[i].2 ∧
      ∀ j (hj : j < rs.length), j ≠ i → Apart rs[i].1 rs[i].2 rs[j].1 rs[j].2) :
    (senv F sa vp st rs ro ret).WFRo := by
  have hget : ∀ r b n, (senv F sa vp st rs ro ret).regions[r]? = some (b, n) →
      (r = 0 ∧ b = F ∧ n = frameBytes) ∨ (r = 1 ∧ b = sa ∧ n = segBytes) ∨
        (r = 2 ∧ b = vp ∧ n = 24) ∨ (∃ i, ∃ hi : i < rs.length, r = i + 3 ∧ rs[i] = (b, n)) := by
    intro r b n h
    simp only [Env.ofMachine] at h
    rcases r with _ | _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
    · simp only [List.getElem?_cons_succ] at h
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
      exact .inr (.inr (.inr ⟨i, hi, rfl, e⟩))
  have hoff : ∀ {i b n} (hi : i < rs.length), rs[i] = (b, n) → Off F sa st.dmem b n :=
    fun hi e ↦ by have := hrs _ (List.getElem_mem hi); rwa [e] at this
  have sym := fun {a c : BitVec 64} {n k : Nat} (h : Apart a n c k) ↦ Hints.apart_symm h
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hwr hne h h' ↦ ?_⟩
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, hi, -, he⟩
    · exact hb.frameNw
    · exact hb.segNw
    · exact hb.vNw
    · exact (hoff hi he).2.1
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, hi, -, he⟩
    · exact hb.frame
    · exact hb.seg
    · exact hb.v
    · exact (hoff hi he).1
  · have hro : r ∉ 2 :: ro := hwr
    rcases hget r b n h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨i, hi, rfl, he⟩ <;>
      rcases hget r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨j, hj, rfl, he'⟩
    all_goals try first
      | exact absurd rfl hne
      | exact absurd List.mem_cons_self hro
    · exact hb.fs
    · exact hb.fv
    · exact (hoff hj he').2.2.1
    · exact sym hb.fs
    · exact hb.sv
    · exact (hoff hj he').2.2.2
    · exact sym (hoff hi he).2.2.1
    · exact sym (hoff hi he).2.2.2
    · have hro' : i + 3 ∉ ro := fun h ↦ hro (List.mem_cons_of_mem _ h)
      have := (hw i hi hro').1; rw [he] at this; exact sym this
    · have hro' : i + 3 ∉ ro := fun h ↦ hro (List.mem_cons_of_mem _ h)
      have := (hw i hi hro').2 j hj (fun e ↦ hne (by rw [e])); rw [he, he'] at this; exact this

section
variable {E : RunCfg} {d : DataMem} {ro : List Nat}

theorem SAcc.nil : SAcc E d ro [] := fun _ _ _ h ↦ by cases h

/-- Two regions. -/
theorem SAcc.two {b b' : BitVec 64} {n n' : Nat} (h0 : ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i) ∧ (3 ∉ ro → E.Wr d (b + BitVec.ofNat 64 i)))
    (h1 : ∀ i < n', E.Rd d (b' + BitVec.ofNat 64 i) ∧ (4 ∉ ro → E.Wr d (b' + BitVec.ofNat 64 i))) : SAcc E d ro [(b, n), (b', n')]
  | 0, _, _, hr => by cases hr; exact h0
  | 1, _, _, hr => by cases hr; exact h1
  | r + 2, b, n, hr => by simp at hr

/-- One region. -/
theorem SAcc.one {b : BitVec 64} {n : Nat} (h0 : ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i) ∧ (3 ∉ ro → E.Wr d (b + BitVec.ofNat 64 i))) :
    SAcc E d ro [(b, n)]
  | 0, _, _, hr => by cases hr; exact h0
  | r + 1, b, n, hr => by simp at hr

/-- One region to read. -/
theorem SAcc.read {b : BitVec 64} {n : Nat} (hro : 3 ∈ ro) (h : ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i)) : SAcc E d ro [(b, n)] :=
  .one fun i hi ↦ ⟨h i hi, fun h ↦ absurd hro h⟩

/-- One region to write. -/
theorem SAcc.own {b : BitVec 64} {n : Nat} (h : ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i) ∧ E.Wr d (b + BitVec.ofNat 64 i)) :
    SAcc E d ro [(b, n)] :=
  .one fun i hi ↦ (h i hi).imp_right fun h _ ↦ h

/-- **The environment's regions are the run's.** -/
theorem senv_in {F sa vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} (hb : EnvE E F sa vp)
    (hrs : SAcc E st.dmem ro rs) : OIn E (senv F sa vp st rs ro ret) := by
  intro r b n h i hi
  match r, h with
  | 0, h => cases h; exact (hb.frame _ _ (Hints.inRange_off0 hi)).imp_right fun h _ ↦ h
  | 1, h => cases h; exact (hb.seg _ _ (Hints.inRange_off0 hi)).imp_right fun h _ ↦ h
  | 2, h => cases h; exact ⟨hb.v _ _ (Hints.inRange_off0 hi), fun h ↦ absurd List.mem_cons_self h⟩
  | r + 3, h => exact (hrs r b n h i hi).imp_right fun hw hro ↦ hw fun h ↦ hro (List.mem_cons_of_mem _ h)

end

variable [Kraken.Labels] {F sa vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
  {ro : List Nat} {ret : BitVec 64}

omit [Kraken.Labels] in
/-- The base of region `r + 3`. -/
theorem senv_base {r : Nat} {b : BitVec 64} {n : Nat} (hr : rs[r]? = some (b, n)) :
    (senv F sa vp st rs ro ret).base (r + 3) = b := by
  simp [Env.base, Env.ofMachine, hr]

omit [Kraken.Labels] in
theorem senv_base0 : (senv F sa vp st rs ro ret).base 0 = F := by simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem senv_base1 : (senv F sa vp st rs ro ret).base 1 = sa := by simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem senv_base2 : (senv F sa vp st rs ro ret).base 2 = vp := by simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem ofInt0 (b : BitVec 64) : b + BitVec.ofInt 64 0 = b := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Kraken.Labels] in
theorem add0 (b : BitVec 64) : b + BitVec.ofNat 64 0 = b := BitVec.add_zero b

/-- **`bodyS`'s state describes a body state**: RSP at the frame's offset `8`, R14 the segment; the
further regions `rs` of sizes `ex`, the registers `k`, the labels and the aliases as given; XMM0 to
XMM3 their atoms. -/
theorem match_body {ex : List Nat} {k : List (Reg64 × Sym)} {lab : List (Label × Nat)}
    {al : List (Sym × Nat × Int)} (hreg : RegionsOk ex rs) (hrsp : rspOf st = F + 8#64)
    (hr14 : reg st .r14 = sa)
    (hk : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (senv F sa vp st rs ro ret)) k)
    (hal : AllOf (fun p => p.1.eval (senv F sa vp st rs ro ret) =
      (senv F sa vp st rs ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hlab : AllOf (fun p => (senv F sa vp st rs ro ret).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) lab) :
    Match (senv F sa vp st rs ro ret) (bodyS ro ex k lab al) st := by
  have hk' : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (senv F sa vp st rs ro ret)) (k ++ body) := by
    refine Links.allOf_append hk ⟨?_, ?_, trivial⟩
    · show rspOf st = F + BitVec.ofInt 64 8
      rw [hrsp]; rfl
    · show reg st .r14 = sa + BitVec.ofInt 64 0
      rw [ofInt0]; exact hr14
  exact (((match_ofMachine_ro (m := st) (regions := (F, frameBytes) :: (sa, segBytes) :: (vp, 24) :: rs)
    (vars := fun _ ↦ 0) (ret := ret) (ro := 2 :: ro) (sregions := [frameBytes, 272, 24] ++ ex)
    (known := k ++ body) (labels := lab) (bounds := []) (aliases := al)
    (by simp only [List.cons_append, List.nil_append, RegionsOk, true_and]; exact ⟨rfl, hreg⟩)
    hk' hlab trivial hal).withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)
      |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)

/-! ## Leaves -/

variable {env : Env} {S : SState} {st' : MachineData} {b0 : Bool} {o0 : Int} {ks : List Reg64}
  {vr : List (RegMm × List Sym)} {rv : List (Reg64 × Sym)} {W : List Write}

omit [Kraken.Labels] in
/-- One write's bytes. -/
theorem wb_one {w : Write} {p : BitVec 64} :
    WB env [w] p ↔ InRange (env.base w.r + BitVec.ofNat 64 w.off) w.n p := by simp [WB]

/-- **A leaf's memory**: kept, changed in its writes only. -/
theorem leaf_mem (hwf : env.WFRo) (O : OkAt env b0 o0 ks vr rv W S st') :
    Kept env.mem0 st'.dmem ∧ SameOutside env.mem0 st'.dmem (WB env W) := by
  refine ⟨O.hm.kept_ro hwf, fun p hp ↦ O.hm.sameOutside_ro hwf p fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦
    hp ⟨w, O.mem ▸ hw, ?_⟩⟩
  rw [Env.base_eq hb]
  exact inRange_add h1 h2

/-- A leaf without writes: the same memory. -/
theorem leaf_same (hwf : env.WFRo) (O : OkAt env b0 o0 ks vr rv [] S st') : st'.dmem = env.mem0 :=
  O.hm.dmem_eq_ro hwf O.mem

/-- **A word a leaf writes**, in region `r`. -/
theorem leaf_put (O : OkAt env b0 o0 ks vr rv W S st') {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {o : Nat} (ho : o + 8 ≤ sz) {v : Sym}
    (hp : puts W r o v = true) : WordAt st'.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  word_written O.hm hb ho fun i hi ↦ by
    have := List.all_eq_true.1 hp i (List.mem_range.2 hi)
    rw [O.mem]; simpa using this

variable {c : SCtx}

/-- **A frame's word a leaf misses.** -/
theorem fw_keep (O : OkAt env b0 o0 ks vr rv W S st') (h0 : env.regions[0]? = some (c.F, frameBytes))
    {o n : Nat} (ho : o + 8 ≤ frameBytes) (hc : clear W o = true) (h : fw c env.mem0 o n) :
    fw c st'.dmem o n :=
  word_kept O.hm h0 ho (fun w hw hr ↦ by
    rw [O.mem] at hw
    have := List.all_eq_true.1 hc w hw
    simp only [hr, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this) h

/-- **A frame's word a leaf writes.** -/
theorem fw_put (O : OkAt env b0 o0 ks vr rv W S st') (h0 : env.regions[0]? = some (c.F, frameBytes))
    {o : Nat} (ho : o + 8 ≤ frameBytes) {v : Sym} (hp : puts W 0 o v = true) :
    fw c st'.dmem o (v.eval env).toNat :=
  leaf_put O h0 ho hp

omit [Kraken.Labels] in
/-- The kept words' offsets. -/
theorem fix_off {p : Nat × Nat} (hp : p ∈ c.fix) : p.1 = 24 ∨ (88 ≤ p.1 ∧ p.1 + 8 ≤ 160) := by
  simp only [SCtx.fix, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The kept words**, at a leaf that misses them. -/
theorem Fix.keep (O : OkAt env b0 o0 ks vr rv W S st') (h0 : env.regions[0]? = some (c.F, frameBytes))
    (hc : clearFix W = true) (h : Fix c env.mem0) : Fix c st'.dmem := fun p hp ↦ by
  have hoff := fix_off hp
  refine word_kept O.hm h0 (by unfold frameBytes; omega) (fun w hw hr ↦ ?_) (h p hp)
  rw [O.mem] at hw
  have := List.all_eq_true.1 hc w hw
  simp only [hr, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at this
  omega

/-- A frame's word loaded. -/
theorem fw_load (h0 : env.base 0 = c.F) {o n : Nat} (h : fw c env.mem0 o n) :
    (Sym.load 0 o 8).eval env = BitVec.ofNat 64 n :=
  ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [h0]; exact h)

omit [Kraken.Labels] in
theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Kraken.Labels] in
/-- **A `Vec`'s elements** where memory agrees on its block. -/
theorem VecW.keep {d d' : DataMem} {h : VecHdr} {l : List Nat} (hv : VecW d h.ptr l)
    (hl : l.length ≤ h.cap.toNat) (hag : ∀ q, InRegions (h.block 4) q → d'.get? q = d.get? q) :
    VecW d' h.ptr l := fun _ hi ↦
  ProverX64V3Clmul.Execute.WalkMem.Spread.vec_word hi hl hag (hv _ hi)

/-! ## The run's regions -/

variable {x : St} {tmp : List Region} {m : MachineData}

/-- A byte of `v`: data memory at the call, not the runtime's nor the segment's blocks'. -/
theorem SCtx.Pre.v_byte (P : c.Pre) {p : BitVec 64} (hp : InRange c.vp 24 p) :
    ¬ c.σ.own p ∧ (c.m0.dmem.get? p).isSome ∧ ¬ InRegions c.h.blocks p ∧ ¬ scratchRet c.m0 c.T p := by
  obtain ⟨⟨h0, h8, h16⟩, hr, ⟨hnw, hst, hown⟩, -, -⟩ := P.args
  have hm : Mapped c.m0.dmem c.vp 24 := fun i hi ↦ by
    have w : ∀ o j n, j < 8 → WordAt c.m0.dmem (c.vp + BitVec.ofNat 64 o) 8 n →
        (c.m0.dmem.get? (c.vp + BitVec.ofNat 64 (o + j))).isSome := fun o j n hj h ↦ by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h.1 j hj
    by_cases h1 : i < 8
    · have := w 0 i _ h1 (by rw [add0]; exact h0)
      rwa [Nat.zero_add] at this
    by_cases h2 : i < 16
    · have := w 8 (i - 8) _ (by omega) h8
      rwa [show 8 + (i - 8) = i by omega] at this
    · have := w 16 (i - 16) _ (by omega) h16
      rwa [show 16 + (i - 16) = i by omega] at this
  refine ⟨?_, mapped_byte hm hp, fun ⟨b, hb, hpb⟩ ↦ ?_, fun hs ↦ ?_⟩
  · have : ¬ c.σ.own (c.vp + BitVec.ofNat 64 (p - c.vp).toNat) := hown _ hp
    rwa [base_off] at this
  · exact not_inRange_of_apart' hnw (P.call.held.disj.1 b (mem_segRegions hb))
      (hr b (mem_segRegions hb)) hp hpb
  · exact not_inRange_of_apart' hnw P.stackNw hst hp hs

/-- **A byte the run leaves as at the call**: data memory then, not the runtime's nor the blocks',
none the run writes, not `TABLE`'s. -/
theorem SInv.same0 (h : SInv c x tmp m) {p : BitVec 64} (h1 : ¬ c.σ.own p)
    (h2 : (c.m0.dmem.get? p).isSome) (h3 : ¬ InRegions c.h.blocks p) (h4 : ¬ TableMem x.tb p)
    (h5 : ¬ c.W p) : m.dmem.get? p = c.m0.dmem.get? p :=
  h.step.frame.2.2.2.1 p fun hh ↦ by
    rcases hh with hh | (hh | hh | hh) | hh | hh
    · exact h1 hh
    · exact h3 hh
    · exact h4 hh
    · exact h5 hh
    · exact h3 hh
    · exact not_isNone_of_isSome h2 hh

/-- A byte of `v` is not `TABLE`'s. -/
theorem SInv.v_table (h : SInv c x tmp m) (P : c.Pre) {p : BitVec 64} (hp : InRange c.vp 24 p) :
    ¬ TableMem x.tb p := by
  obtain ⟨-, -, ⟨hnw, -, -⟩, hoff, -⟩ := P.args
  obtain ⟨ht, hb⟩ := hoff _ (List.mem_singleton_self _)
  obtain ⟨v1, v2, v3, -⟩ := P.v_byte hp
  have hT := P.call.toSegOn.held.table
  rintro (hpT | ⟨y, hy, b, hby, hpb⟩)
  · exact not_inRange_of_apart' hnw hT.2.1 ht hp hpT
  · cases hc : c.tb with
    | some z =>
      have e : x.tb = c.tb := h.step.table (by rw [hc]; rfl)
      rw [hc] at e
      rw [e] at hy
      cases hy
      rw [hc] at hT
      exact not_inRange_of_apart' hnw (hT.2.2.2.2.2.2.2.1 b hby).2.2 (hb _ hc b hby) hp hpb
    | none =>
      have hbn : b ∈ tableNew c.tb x.tb := by rw [hc, hy]; exact hby
      rcases (handed_byte (h.step.tableHanded b hbn) hpb).1 with hh | hh | hh
      · exact v1 hh
      · exact not_isNone_of_isSome v2 hh
      · exact v3 hh

/-- A byte of `v` is none the run writes, nor of a block it holds. -/
theorem SInv.v_off (h : SInv c x tmp m) (P : c.Pre) {p : BitVec 64} (hp : InRange c.vp 24 p) :
    ¬ c.W p ∧ ¬ InRegions (x.h.blocks ++ tmp) p := by
  obtain ⟨-, hr, ⟨hnw, -, -⟩, -, -⟩ := P.args
  obtain ⟨v1, v2, v3, v4⟩ := P.v_byte hp
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro (hh | hh | hh)
    · exact v4 (scratchRet_of_scratch' hh)
    · exact not_inRange_of_apart' hnw (P.call.held.disj.1 _ List.mem_cons_self)
        (hr _ List.mem_cons_self) hp hh
    · obtain ⟨r, hrm, hpr⟩ := P.call.held.segW_notOwned (.inr (.inr hh))
      exact not_inRange_of_apart' hnw (P.call.held.disj.1 r hrm) (hr r hrm) hp hpr
  · rcases h.step.src hb with hh | hh | hh
    · exact v1 hh
    · exact not_isNone_of_isSome v2 hh
    · exact v3 hh

/-- A byte of `v` keeps its value through the run. -/
theorem SInv.v_same (h : SInv c x tmp m) (P : c.Pre) {p : BitVec 64} (hp : InRange c.vp 24 p) :
    m.dmem.get? p = c.m0.dmem.get? p := by
  obtain ⟨v1, v2, v3, -⟩ := P.v_byte hp
  exact h.same0 v1 v2 v3 (h.v_table P hp) (h.v_off P hp).1

/-- **`v`'s word** through the run. -/
theorem SInv.v_word (h : SInv c x tmp m) (P : c.Pre) : WordE m.dmem c.vp c.v := by
  obtain ⟨⟨h0, h8, h16⟩, -⟩ := P.args
  have tr : ∀ o n, o + 8 ≤ 24 → WordAt c.m0.dmem (c.vp + BitVec.ofNat 64 o) 8 n →
      WordAt m.dmem (c.vp + BitVec.ofNat 64 o) 8 n := fun o n ho hw ↦
    WordAt.of_agree hw fun i hi ↦ by
      rw [addr_add]; exact h.v_same P (Hints.inRange_off0 (by omega))
  refine ⟨?_, tr 8 _ (by decide) h8, tr 16 _ (by decide) h16⟩
  have := tr 0 _ (by decide) (by rw [add0]; exact h0)
  rwa [add0] at this

/-- **The return address** through the run: a byte at the entry's RSP. -/
theorem SInv.ret_same (h : SInv c x tmp m) (P : c.Pre) {i : Nat} (hi : i < 8) :
    m.dmem.get? (c.R + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.R + BitVec.ofNat 64 i) := by
  have ht := P.R_top
  have hT := P.T_le
  have hN : (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := toNat_add_of_lt (by omega)
  have hs : scratchRet c.m0 c.T (c.R + BitVec.ofNat 64 i) := by rw [P.stack_iff, hN]; omega
  obtain ⟨h1, h2, h3⟩ := P.stack0 hs
  refine h.same0 h2 h1 h3 (fun ht ↦ (h.off P (.inl hs)).2.2 (.inr (.inl ht))) ?_
  rintro (hh | hh | hh)
  · rw [P.scratch_iff, hN] at hh; omega
  · exact (P.call.toSegOn.foot (.inl (P.call.held.segW_notOwned (.inl hh)))).2.1 hs
  · exact (P.call.toSegOn.foot (.inl (P.call.held.segW_notOwned (.inr (.inr hh))))).2.1 hs

/-- The frame, the segment and `v` are the run's. -/
theorem SCtx.Pre.envE (P : c.Pre) : EnvE c.E c.F c.sa c.vp :=
  ⟨fun d _ hq ↦ P.stkE (P.frame_stack hq) d, P.acc.seg.seg, P.acc.v⟩

/-- **A walk's environment is the run's.** -/
theorem SCtx.Pre.env_in (P : c.Pre) {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (h : SAcc c.E st.dmem ro rs) : OIn c.E (senv c.F c.sa c.vp st rs ro ret) := senv_in P.envE h

/-- A GOT slot is the run's to read. -/
theorem SCtx.Pre.gotE (P : c.Pre) {l : Label} (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr") {d : DataMem} {ro : List Nat} (hro : 3 ∈ ro) :
    SAcc c.E d ro [(gotAddr l, 8)] := .read hro fun _ hi ↦ P.acc.got d l hl hne _ (Hints.inRange_off0 hi)

/-- **The frame, the segment and `v`** in a run. -/
theorem SInv.base (h : SInv c x tmp m) (P : c.Pre) : Base c.F c.sa c.vp m.dmem := by
  have H := P.call.held
  have hS : (c.sa, segBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g :=
    List.mem_cons_self
  obtain ⟨-, hr, ⟨hnw, -, -⟩, -, -⟩ := P.args
  have hk := h.kept
  have hv : Mapped m.dmem c.vp 24 := fun i hi ↦ hk _ (P.v_byte (Hints.inRange_off0 hi)).2.1
  refine ⟨fun i hi ↦ hk _ (P.stack0 (P.frame_stack (Hints.inRange_off0 hi))).1, P.frameNw,
    fun i hi ↦ hk _ (H.mapped _ List.mem_cons_self i hi), H.disj.1 _ hS, hv, hnw, ?_, ?_,
    Hints.apart_symm (hr _ hS)⟩
  · refine apart_of_bytes (x := (c.F, frameBytes)) (b := (c.sa, segBytes)) P.frameNw (H.disj.1 _ hS)
      (Nat.succ_pos _) (Nat.succ_pos _) fun p h1 h2 ↦ ?_
    exact (P.call.toSegOn.foot (.inl ⟨_, hS, h2⟩)).2.1 (P.frame_stack h1)
  · exact apart_of_bytes (x := (c.F, frameBytes)) (b := (c.vp, 24)) P.frameNw hnw
      (Nat.succ_pos _) (Nat.succ_pos _) fun p h1 h2 ↦ (P.v_byte h2).2.2.2 (P.frame_stack h1)

/-- **A further region** of bytes of data memory, off the stack and the segment's bytes. -/
theorem SInv.off_of (h : SInv c x tmp m) (P : c.Pre) {b : BitVec 64} {n : Nat} (hnw : NoWrap b n)
    (hn : 0 < n) (hb : ∀ p, InRange b n p → (m.dmem.get? p).isSome ∧ ¬ scratchRet c.m0 c.T p ∧
      ¬ InRange c.sa segBytes p) : Off c.F c.sa m.dmem b n := by
  have B := h.base P
  refine ⟨fun i hi ↦ (hb _ (Hints.inRange_off0 hi)).1, hnw, ?_, ?_⟩
  · exact apart_of_bytes (x := (c.F, frameBytes)) (b := (b, n)) P.frameNw hnw (Nat.succ_pos _) hn
      fun p h1 h2 ↦ (hb p h2).2.1 (P.frame_stack h1)
  · exact apart_of_bytes (x := (c.sa, segBytes)) (b := (b, n)) B.segNw hnw (Nat.succ_pos _) hn
      fun p h1 h2 ↦ (hb p h2).2.2 h1

/-- **A block held is apart from `v`.** -/
theorem SInv.v_blk (h : SInv c x tmp m) (P : c.Pre) {r : Region} (hr : r ∈ x.h.blocks ++ tmp) :
    Apart c.vp 24 r.1 r.2 :=
  apart_of_bytes (x := (c.vp, 24)) (b := r) P.args.2.2.1.1 (h.la.2.2 r (h.live hr)).2.1 (Nat.succ_pos _)
    (h.bheld.pos r hr) fun _ h1 h2 ↦ (h.v_off P h1).2 ⟨r, hr, h2⟩

/-- **A block of the segment's** is a further region. -/
theorem SInv.offBlk (h : SInv c x tmp m) (P : c.Pre) {r : Region} (hr : r ∈ x.h.blocks) :
    Off c.F c.sa m.dmem r.1 r.2 := by
  have H := h.held
  have hrm := mem_segRegions (sa := c.sa) (ga := c.ga) (pgt := c.pgt) (n := c.n) (pg := c.pg)
    (gh := c.gh) (t := x.s.mem.g) hr
  refine h.off_of P (H.disj.1 r hrm) (H.pos r hr) fun p hp ↦ ?_
  obtain ⟨-, h2, h3⟩ := (h.onTop P).foot (.inl ⟨r, hrm, hp⟩)
  refine ⟨h3, h2, fun hs ↦ ?_⟩
  exact not_inRange_of_apart' (H.disj.1 _ List.mem_cons_self) (H.disj.1 r hrm)
    (fixed_apart H (.inl List.mem_cons_self) hr) hs hp

/-- **A block of `spread`'s own** is a further region. -/
theorem SInv.offTmp (h : SInv c x tmp m) (P : c.Pre) {r : Region} (hr : r ∈ tmp) :
    Off c.F c.sa m.dmem r.1 r.2 := by
  have hl := h.live (List.mem_append_right _ hr)
  refine h.off_of P (h.la.2.2 r hl).2.1 (h.pos r hr) fun p hp ↦ ?_
  obtain ⟨h1, -, h3⟩ := h.off P (.inr ⟨r, hr, hp⟩)
  exact ⟨h1, h.tmp_stack P ⟨r, hr, hp⟩, fun hs ↦ h3 (.inl ⟨_, List.mem_cons_self, hs⟩)⟩

/-- **A page, or the page table**, is a further region. -/
theorem SInv.offFix (h : SInv c x tmp m) (P : c.Pre) {r : Region}
    (hr : r ∈ (c.ga, gpowBytes) :: (c.pgt, 8 * c.n) :: pageRegs c.pg c.n) (hn : 0 < r.2) :
    Off c.F c.sa m.dmem r.1 r.2 := by
  have H := h.held
  have mem : ∀ (hh : SegHdrs) (t : GPow), r ∈ segRegions c.sa c.ga c.pgt c.n c.pg hh c.gh t :=
    fun hh t ↦ mem_segRegions_iff.2 (.inl (.inl (List.mem_cons_of_mem _ hr)))
  have hrm := mem x.h x.s.mem.g
  refine h.off_of P (H.disj.1 r hrm) hn fun p hp ↦ ?_
  obtain ⟨-, h2, h3⟩ := (h.onTop P).foot (.inl ⟨r, hrm, hp⟩)
  refine ⟨h3, h2, fun hs ↦ ?_⟩
  refine not_inRange_of_apart' (H.disj.1 _ List.mem_cons_self) (H.disj.1 r hrm)
    ((List.pairwise_cons.1 (show ((c.sa, segBytes) :: ((c.ga, gpowBytes) :: (c.pgt, 8 * c.n) ::
      pageRegs c.pg c.n ++ x.h.blocks ++ c.gh.blocks x.s.mem.g)).Pairwise Ap from H.disj.2)).1 r
      (List.mem_append_left _ (List.mem_append_left _ hr))) hs hp

/-- **A page is apart from `v`.** -/
theorem SCtx.Pre.v_fix (P : c.Pre) {r : Region}
    (hr : r ∈ (c.ga, gpowBytes) :: (c.pgt, 8 * c.n) :: pageRegs c.pg c.n) : Apart c.vp 24 r.1 r.2 :=
  P.args.2.1 r (mem_segRegions_iff.2 (.inl (.inl (List.mem_cons_of_mem _ hr))))

/-- **A GOT slot** is a further region. -/
theorem SInv.offGot (h : SInv c x tmp m) (P : c.Pre) {l : Label} (hl : l ∈ runtimeSyms) :
    Off c.F c.sa m.dmem (gotAddr l) 8 := by
  obtain ⟨hw, hnw, -⟩ := h.step.frame.2.2.2.2.2.1.1 l hl
  have e : ∀ {p}, InRange (gotAddr l) 8 p → ∃ i < 8, p = gotAddr l + BitVec.ofNat 64 i := fun hp ↦
    ⟨_, hp, (base_off _ _).symm⟩
  refine h.off_of P hnw (by decide) fun p hp ↦ ?_
  obtain ⟨i, hi, rfl⟩ := e hp
  exact ⟨hw.1 i hi, P.call.rt.2.2.2.2.2 l hl i hi,
    P.call.held.got _ List.mem_cons_self l hl i hi⟩

/-! ## The invariant at a leaf -/

/-- **The invariant at a leaf that writes only the frame.** -/
theorem SInv.leafF (h : SInv c x tmp m) (P : c.Pre) (hwf : env.WFRo)
    (h0 : env.regions[0]? = some (c.F, frameBytes)) (hm : env.mem0 = m.dmem)
    (O : OkAt env b0 o0 ks vr rv W S st') (hW : onFrame W = true) (hdf : env.df = false) :
    SInv c x tmp st' := by
  obtain ⟨hk, hs⟩ := leaf_mem hwf O
  rw [hm] at hk hs
  refine h.write P hk hs (fun p ⟨w, hw, hp⟩ ↦ .inl (P.frame_scratch ?_)) (O.hm.df.trans hdf)
  have := List.all_eq_true.1 hW w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rw [this.1, Env.base_eq h0] at hp
  exact inRange_of_off (n := 160) (by have := P.frameNw; unfold NoWrap at this ⊢; omega) this.2 hp

/-- **The invariant at a leaf that writes the frame and region 3**, bytes of `spread`'s own. -/
theorem SInv.leafT (h : SInv c x tmp m) (P : c.Pre) (hwf : env.WFRo)
    (h0 : env.regions[0]? = some (c.F, frameBytes)) (hm : env.mem0 = m.dmem) {b : BitVec 64} {n : Nat}
    (h3 : env.regions[3]? = some (b, n)) (hb : ∀ q, InRange b n q → InRegions tmp q)
    (O : OkAt env b0 o0 ks vr rv W S st')
    (hW : ∀ w ∈ W, (w.r = 0 ∧ w.off + w.n ≤ 160) ∨ (w.r = 3 ∧ w.off + w.n ≤ n)) (hdf : env.df = false) :
    SInv c x tmp st' := by
  obtain ⟨hk, hs⟩ := leaf_mem hwf O
  rw [hm] at hk hs
  refine h.write P hk hs (fun p ⟨w, hw, hp⟩ ↦ ?_) (O.hm.df.trans hdf)
  rcases hW w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩
  · rw [hr, Env.base_eq h0] at hp
    exact .inl (P.frame_scratch (inRange_of_off (n := 160)
      (by have := P.frameNw; unfold NoWrap at this ⊢; omega) hn hp))
  · rw [hr, Env.base_eq h3] at hp
    exact .inr (hb p (inRange_of_off (hwf.noWrap _ _ _ h3) hn hp))

/-- **A block's bytes at a leaf that writes only the frame.** -/
theorem SInv.leafF_blk (h : SInv c x tmp m) (P : c.Pre) (hwf : env.WFRo)
    (h0 : env.regions[0]? = some (c.F, frameBytes)) (hm : env.mem0 = m.dmem)
    (O : OkAt env b0 o0 ks vr rv W S st') (hW : onFrame W = true) {q : BitVec 64}
    (hq : InRegions tmp q) : st'.dmem.get? q = m.dmem.get? q := by
  rw [← hm]
  refine (leaf_mem hwf O).2 q fun ⟨w, hw, hp⟩ ↦ h.tmp_stack P hq (P.frame_stack ?_)
  have := List.all_eq_true.1 hW w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rw [this.1, Env.base_eq h0] at hp
  exact inRange_of_off (n := frameBytes) P.frameNw (this.2.trans (by decide)) hp

/-- **The environment of the body**, no further region. -/
theorem SInv.wf0 (h : SInv c x tmp m) (P : c.Pre) {ret : BitVec 64} :
    (senv c.F c.sa c.vp m [] [] ret).WFRo :=
  senv_wf (h.base P) (fun _ he ↦ absurd he List.not_mem_nil) fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- **The environment of the body with one further region.** -/
theorem SInv.wf1 (h : SInv c x tmp m) (P : c.Pre) {ret b : BitVec 64} {n : Nat} {ro : List Nat}
    (hO : Off c.F c.sa m.dmem b n) (hv : 3 ∉ ro → Apart c.vp 24 b n) :
    (senv c.F c.sa c.vp m [(b, n)] ro ret).WFRo := by
  refine senv_wf (h.base P) (fun e he ↦ by rw [List.mem_singleton.1 he]; exact hO) fun i hi hro ↦ ?_
  obtain rfl : i = 0 := by simp only [List.length_singleton] at hi; omega
  exact ⟨hv hro, fun j hj hne ↦ by simp only [List.length_singleton] at hj; omega⟩

/-! ## The frame across a call -/

/-- **A byte of the frame is above a callee's stack**, RSP at the frame's base. -/
theorem SCtx.Pre.frame_above (P : c.Pre) (hr : rspOf m = c.F) {o : Nat} (ho : o < frameBytes) :
    scratchRet c.m0 c.T (c.F + BitVec.ofNat 64 o) ∧ ¬ scratch m c.S (c.F + BitVec.ofNat 64 o) := by
  have h1 := P.F_toNat
  have h2 := P.T_le
  have h3 := P.F_add ho
  unfold SCtx.T at h2
  refine ⟨P.frame_stack (Hints.inRange_off0 ho), fun hs ↦ ?_⟩
  rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hr, h1]; omega), hr, h1, h3] at hs
  omega

omit [Kraken.Labels] in
/-- **The frame's words across a call** that keeps its bytes. -/
theorem fw_agree {d d' : DataMem} {o n : Nat}
    (hag : ∀ i, o ≤ i → i < o + 8 → d'.get? (c.F + BitVec.ofNat 64 i) = d.get? (c.F + BitVec.ofNat 64 i))
    (h : fw c d o n) : fw c d' o n :=
  WordAt.of_agree h fun i hi ↦ by rw [addr_add]; exact hag _ (by omega) (by omega)

omit [Kraken.Labels] in
theorem Fix.agree {d d' : DataMem}
    (hag : ∀ i, i < frameBytes → (i < 32 ∨ 88 ≤ i) →
      d'.get? (c.F + BitVec.ofNat 64 i) = d.get? (c.F + BitVec.ofNat 64 i))
    (h : Fix c d) : Fix c d' := fun p hp ↦ by
  have := fix_off hp
  exact fw_agree (fun i h1 h2 ↦ hag i (by unfold frameBytes; omega) (by omega)) (h p hp)

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
