module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.MemCall
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith

/-!
# B-E3's op handlers: what their cuts share (x86-64)

An op handler (`Xor`/`Mul`, `Set`, `Jump`) runs from its entry `m0` in the loop's state `s0`
(`OpPre`) through cuts; at each, `OpRun`: the loop's state `s` at the machine (`On`), a `Step` from
`s0`, the fixed locals and the iteration's kept, the bytecode count's slot (`1264`).

- `slot_load`, `mem_load`: a walk's load of a frame slot or a `Mem` word, as the word.
- `OpPre.fields`: the op's fields (`opFields`) at its place; `reg_of_word`: a register the
  dispatch loaded a field into is the field.
- `On.slot_kept`: a leaf keeps a frame word its writes miss (the bytecode count's, `1264`, which
  is not among the locals `On.leaf` keeps).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3

open ProverX64V3Clmul.Runtime (SpecAt)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Op)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun (pageCells)


@[expose] public section

variable [Host] {c : Ctx} {s s0 : LS} {L : Nat} {m m0 m' : MachineData}

/-- **At a cut of an op handler** entered at `m0` in `s0`: the loop in `s` (`On`), a `Step` from
`s0`, the fixed locals kept, the iteration's locals and the bytecode count's slot as at the entry. -/
structure OpRun (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (s : LS) (m : MachineData) :
    Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  iter : IterLocals c s0.r.pc s0.r.steps s0.r.fp m.dmem
  count : WordAt m.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)

/-- A frame slot's word, as a walk's load from region `0`. -/
theorem slot_load {ex : List Region} {ro : List Nat} {ret : BitVec 64} {o n v : Nat}
    (h : WordAt m.dmem (c.slot o) n v) :
    (c.env m ex ro ret).load 0 (o + 8) n = BitVec.ofNat 64 v := by
  apply E1.load_of_wordAt
  rw [E1.env_base0, show c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o by
    simpa using (c.slot_add o 0).symm]
  exact h

/-- A `Mem` word, as a walk's load from region `2`. -/
theorem mem_load {ex : List Region} {ro : List Nat} {ret : BitVec 64} {o n v : Nat}
    (h : WordAt m.dmem (c.ma + BitVec.ofNat 64 o) n v) :
    (c.env m ex ro ret).load 2 o n = BitVec.ofNat 64 v := by
  apply E1.load_of_wordAt
  rw [Env.base_eq (c.env_base_fixed m ex ro ret (j := 2) (r := (c.ma, memBytes)) rfl)]
  exact h

/-- **A page index of a cell in the pages fails no bounds check** `i < b`, `b` the pages' count. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.page_deadR (h : On c s L m) {env : Env} {a : Nat} {i b : Sym}
    (hc : (SBool.not (.cmp .ult .W64 i b)).eval env = true) (ha : a < pageCells * s.mem.pages)
    (hi : i.eval env = BitVec.ofNat 64 (a / pageCells)) (hb : b.eval env = BitVec.ofNat 64 s.mem.pages) : False := by
  refine E1.not_ult_dead hc hi hb ?_ (by have := E1.wordAt_lt h.held.mem.mem.pages.len; simpa using this)
  rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
  exact ha

/-- The same with the pages' count read from the `Mem`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.page_dead (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64} {a : Nat}
    {i : Sym} (hc : (SBool.not (.cmp .ult .W64 i (.load 2 16 8))).eval (c.env m ex ro ret) = true)
    (ha : a < pageCells * s.mem.pages) (hi : i.eval (c.env m ex ro ret) = BitVec.ofNat 64 (a / pageCells)) : False :=
  h.page_deadR hc ha hi (mem_load (o := 16) h.held.mem.mem.pages.len)

/-- **The op's fields** at its place in the plan. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.OpPre.fields {op : Op} (h : OpPre c s L op m) :
    opFields m.dmem (c.ph.ops + BitVec.ofNat 64 (48 * s.r.pc)) op := by
  obtain ⟨-, -, hf⟩ := (c.K.shared_plan _ _ _ _ _ h.on.held.shared).ops s.r.pc h.pcLt
  have hop : c.plan.prog[s.r.pc]'h.pcLt = op :=
    Option.some.inj ((getElem?_pos c.plan.prog s.r.pc h.pcLt).symm.trans h.op)
  rwa [hop] at hf

omit [Host] in
/-- A `u32` field the dispatch loaded into a register: the register is the field. -/
theorem reg_of_word {d : DataMem} {a : BitVec 64} {x : BitVec 64} {v : Nat}
    (hx : WordAt d a 4 x.toNat) (hv : WordAt d a 4 v) : x = BitVec.ofNat 64 v := by
  rw [← wordAt_unique hx hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## A frame word a leaf keeps -/

/-- **A leaf keeps a frame word** its writes miss: from the loop's state at `m`, a leaf's machine
`m'` whose writes lie in `lim` (`writesWithin`) holds slot `o`'s `n` bytes as `m` did when every
range of `lim` in region `0` misses the slot's offsets `[o + 8, o + 8 + n)` and every other range
lies in its region (the other regions are apart from the frame). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.slot_kept (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hro : 0 ∉ ro)
    {o n v : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hmiss : lim.all (fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
      else decide (q.2.2 ≤ ((fixedSizes ++ ex.map (·.2))[q.1]?).getD 0)) = true)
    (hword : WordAt m.dmem (c.slot o) n v) : WordAt m'.dmem (c.slot o) n v := by
  have hs := hm.sameOutside_within hwf hw
  have hnw := h.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  refine hword.of_agree fun i hi ↦ hs _ ?_
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hp := slot_range hnw hle hn (Hints.inRange_off0 (b := c.slot o) hi)
  have hq' := List.all_eq_true.mp hmiss q hq
  by_cases hq0 : q.1 = 0
  · rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [hq0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hq'
    omega
  · simp only [hq0, ↓reduceIte, decide_eq_true_eq] at hq'
    have hsz : sz = ((fixedSizes ++ ex.map (·.2))[q.1]?).getD 0 := by
      have : (c.fixedRegs ++ ex)[q.1]? = some (b, sz) := hb
      have hm := congrArg (Option.map (·.2)) this
      rw [← List.getElem?_map] at hm
      show sz = (((c.fixedRegs ++ ex).map (·.2))[q.1]?).getD 0
      rw [hm]; rfl
    have hap := hwf.disjointOf 0 q.1 (c.R - 8#64) b frameBytes sz hro (Ne.symm hq0) hb0 hb
    unfold NoWrap at hnw
    have hF : frameBytes = 2696 := rfl
    omega

/-! ## A leaf's writes -/

/-- The bytes a leaf may have written: the ranges `lim` of the walk's regions. -/
def LeafW [Kraken.Labels] (c : Ctx) (m : MachineData) (ex : List Region) (ro : List Nat)
    (ret : BitVec 64) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ lim, ∃ b sz, (c.env m ex ro ret).regions[q.1]? = some (b, sz) ∧
    b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2

/-- **A walk's leaf that wrote only the handler's spills**, at any RSP (a call leaf): memory changed
only in `lim` (`LeafW`), frame bytes or the hint name's, off what `Held` reads and the fixed
locals; the locals kept. (`On.leaf` with RSP back at `R`.) -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.leafW (h : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {hl : Bool}
    (hok : frameFree hl ro lim = true) :
    Kept m.dmem m'.dmem ∧ SameOutside m.dmem m'.dmem (LeafW c m ex ro ret lim) ∧
      (∀ p, LeafW c m ex ro ret lim p →
        (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
          ¬ HeldReads c s p ∧ ¬ slotBytes c p) ∧ KeepsLocals c hl m m' := by
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hw
  have hnw := h.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  simp only [frameFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq, List.all_eq_true, List.mem_append, Bool.or_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨hro0, hall⟩ := hok
  have hb2 : (c.env m ex ro ret).regions[2]? = some (c.ma, memBytes) := rfl
  -- The frame and the `Mem` are apart.
  have hap : Apart (c.R - 8#64) frameBytes c.ma memBytes :=
    h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide) rfl rfl
  have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  -- A written byte is in the frame, in a range of `lim` that misses `rs`'s, or the hint name's
  -- and not the frame's.
  have hin : ∀ p, (∃ q ∈ lim, ∃ b sz, (c.env m ex ro ret).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      (InRange (c.R - 8#64) frameBytes p ∧ ∀ r, r ∈ spillRanges ∨ r ∈ localRanges hl →
        ¬ ((c.R - 8#64).toNat + r.1 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + r.1 + r.2)) ∨
      (InRange c.hintName.1 c.hintName.2 p ∧ ¬ InRange (c.R - 8#64) frameBytes p) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rcases hall q hq with ⟨⟨hq0, hqF⟩, hmiss⟩ | ⟨⟨hq2, hlo⟩, hhi⟩
    · rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold NoWrap at hnw
      refine .inl ⟨by rw [inRange_iff hnw]; omega, fun r hr ⟨h3, h4⟩ ↦ ?_⟩
      have := hmiss r hr
      omega
    · rw [hq2, hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hn := name_range hnwM (p := p) (by omega) (by omega)
      have hpM : InRange c.ma memBytes p := by
        unfold NoWrap at hnwM
        rw [inRange_iff hnwM]
        have : memBytes = 768 := rfl
        omega
      exact .inr ⟨hn, fun hf ↦ not_inRange_of_apart hap.symm hnwM hnw hpM hf⟩
  -- A frame byte of a local or of what `Held` reads there is not written.
  have hspill : ∀ p : BitVec 64, (∃ r : Nat × Nat, (r ∈ spillRanges ∨ r ∈ localRanges hl) ∧
      (c.R - 8#64).toNat + r.1 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + r.1 + r.2) →
      ¬ (∃ q ∈ lim, ∃ b sz, (c.env m ex ro ret).regions[q.1]? = some (b, sz) ∧
        b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) := by
    rintro p ⟨r, hr, hr'⟩ hw
    rcases hin p hw with ⟨-, hmiss⟩ | ⟨-, hnf⟩
    · exact hmiss r hr hr'
    · have hle : r.1 + r.2 ≤ frameBytes := by
        rcases hr with hr | hr
        · exact spillRanges_le r hr
        · exact localRanges_le hl r hr
      have hnw' := hnw
      unfold NoWrap at hnw'
      exact hnf (by rw [inRange_iff hnw']; omega)
  have hW : ∀ p, (∃ q ∈ lim, ∃ b sz, (c.env m ex ro ret).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      InRange (c.R - 8#64) frameBytes p ∨ InRange c.hintName.1 c.hintName.2 p := fun p hp ↦
    (hin p hp).imp (·.1) (·.1)
  refine ⟨hk, hs, fun p hp ↦ ?_, ?_⟩
  · refine ⟨(hW p hp).imp_right .inl, h.not_heldReads ((hW p hp).imp_right .inl) (fun h1 ↦ ?_)
      (fun h1 ↦ ?_) (fun h1 ↦ ?_), fun h1 ↦ ?_⟩
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inl h1); exact hspill p ⟨r, .inl hr, hr'⟩ hp
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inl h1)); exact hspill p ⟨r, .inl hr, hr'⟩ hp
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inr h1)); exact hspill p ⟨r, .inl hr, hr'⟩ hp
    · obtain ⟨r, hr, hr'⟩ := local_range (hl := hl) hnw (.inl h1)
      exact hspill p ⟨r, .inr hr, hr'⟩ hp
  · intro p hp
    obtain ⟨r, hr, hr'⟩ := local_range hnw hp
    exact hs p (hspill p ⟨r, .inr hr, hr'⟩)

/-- **A capacity overflow in a call on the `Mem`** from a walk's leaf is a `Wide` one. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.leaf_wide (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {hl : Bool} (hok : frameFree hl ro lim = true) (hrsi : reg m' .rsi = c.ma)
    (hb : TextCalls c.rt c.S → ¬ ProgramIs NoLongName m'.dmem (reg m' .rsi)) : c.Wide := by
  obtain ⟨hk, hs, hW, -⟩ := h.leafW hwf hm hw hok
  exact Held.wideMem (h.held.of_agree hk fun p hp ↦ hs p fun hw' ↦ (hW p hw').2.1 hp) hrsi hb


/-- **A call keeps the frame above `R`** but where it gives (`G`): from the loop's state at `m0`,
the call's entry `m` (RSP `R - 8`) and its return in `RtPost`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.rtPost_keeps {m0 m m' : MachineData}
    (h : On c s L m0) (hrsp : rspOf m = c.R - 8#64) (hk0 : Kept m0.dmem m.dmem) {σ' : RtState}
    {G R : BitVec 64 → Prop} (hpost : RtPostRel c.rt c.S s.σ σ' G R m m') {p : BitVec 64}
    (hp : InRange c.R walkFrame p) (hG : ¬ G p) : m'.dmem.get? p = m.dmem.get? p := by
  have hnw := h.frame_noWrap
  obtain ⟨hS, hR⟩ := h.stackN
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  unfold NoWrap at hnw
  rw [Runtime.inRange_iff (by omega)] at hp
  have hpF : InRange (c.R - 8#64) frameBytes p := by rw [Runtime.inRange_iff hnw]; omega
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  refine hpost.2.2.2.1 p ?_
  rintro (ho | hsc | hg | hn)
  · exact h.held.notOwned p ⟨c.frameReg, hFr, hpF⟩ ho
  · unfold scratch at hsc
    have hst : (rspOf m - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
      rw [hrsp, KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8]
    rw [Runtime.inRange_iff (by rw [hst]; omega), hst] at hsc
    omega
  · exact hG hg
  · have hm0 := h.held.mapped c.frameReg (by simp [Ctx.fixedRegs])
      ((p - (c.R - 8#64)).toNat) (by
        unfold InRange at hpF; exact hpF)
    rw [show c.frameReg.1 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p by
      show c.R - 8#64 + _ = p
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel] at hm0
    have := hk0 p hm0
    revert hn this
    cases m.dmem.get? p <;> simp

/-! ## A copy -/

omit [Host] in
/-- **A leaf's copy**: where each of the `n` bytes from `b` (region `r`) the leaf's newest writes
take from a load of region `r0` at the byte `off + i`, mapped, `m'` holds the environment's byte. -/
theorem copy_bytes [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {r r0 : Nat} {b : BitVec 64} {sz n off : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hn : n ≤ sz)
    (hcp : ∀ i < n, ∃ o w t, findWrite r i S.mem = some (.load r0 o w, t) ∧ t < w ∧ w ≤ 8 ∧
      o + t = off + i)
    (hmap : ∀ i < n, (env.mem0.get? (env.base r0 + BitVec.ofNat 64 (off + i))).isSome) :
    ∀ i < n, m'.dmem.get? (b + BitVec.ofNat 64 i) =
      env.mem0.get? (env.base r0 + BitVec.ofNat 64 (off + i)) := by
  intro i hi
  obtain ⟨o, w, t, hf, ht, hw, ho⟩ := hcp i hi
  rw [hm.mem r b sz hb i (by omega)]
  unfold memByte
  rw [hf]
  show some (Sym.byteOf (env.load r0 o w) t) = _
  rw [byteOf_load ht hw, ho]
  have := hmap i hi
  revert this
  cases env.mem0.get? (env.base r0 + BitVec.ofNat 64 (off + i)) <;> simp

/-- **A frame range a leaf's `frameFree` check passes** (region `0`'s `[lo, hi)`): its bytes are
frame bytes, off what `Held` reads and the fixed locals. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.range_free (h : On c s L m) {lo hi : Nat}
    (hok : frameFree false [] [(0, lo, hi)] = true) {p : BitVec 64}
    (hp : (c.R - 8#64).toNat + lo ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + hi) :
    InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
  have hnw := h.frame_noWrap
  simp only [frameFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq, List.all_eq_true, List.mem_append, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hok
  obtain ⟨-, hq⟩ := hok
  rcases hq with ⟨⟨-, hF⟩, hmiss⟩ | ⟨⟨h2, -⟩, -⟩
  · have hpF : InRange (c.R - 8#64) frameBytes p := by
      have hnw' := hnw
      unfold NoWrap at hnw'
      rw [Runtime.inRange_iff hnw']; omega
    have hno : ∀ r, r ∈ spillRanges ∨ r ∈ localRanges false →
        ¬ ((c.R - 8#64).toNat + r.1 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + r.1 + r.2) :=
      fun r hr hr' ↦ by have := hmiss r hr; omega
    refine ⟨hpF, h.not_heldReads (.inl hpF) (fun h1 ↦ ?_) (fun h1 ↦ ?_) (fun h1 ↦ ?_), fun h1 ↦ ?_⟩
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inl h1); exact hno r (.inl hr) hr'
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inl h1)); exact hno r (.inl hr) hr'
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inr h1)); exact hno r (.inl hr) hr'
    · obtain ⟨r, hr, hr'⟩ := local_range (hl := false) hnw (.inl h1)
      exact hno r (.inr hr) hr'
  · exact absurd h2 (by decide)

omit [Host] in
/-- A fixed local's byte is a frame byte from `R`, off region `0`'s `[lo, hi)` when the check
`frameFree` passes for it. -/
theorem slot_not_range {lo hi : Nat} (hnw : NoWrap (c.R - 8#64) frameBytes)
    (hok : frameFree false [] [(0, lo, hi)] = true) {p : BitVec 64} (hp : slotBytes c p) :
    InRange c.R walkFrame p ∧
      ¬ ((c.R - 8#64).toNat + lo ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + hi) := by
  simp only [frameFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq, List.all_eq_true, List.mem_append, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hok
  obtain ⟨r, hr, h1, h2⟩ := local_range (hl := false) hnw (.inl hp)
  have hle := localRanges_le false r hr
  have h8 : ∀ r ∈ localRanges false, 8 ≤ r.1 := by decide
  have h8r := h8 r hr
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  unfold NoWrap at hnw
  have hR8 : (c.R - 8#64).toNat + 8 = c.R.toNat := by
    have : c.R = c.R - 8#64 + 8#64 := (BitVec.sub_add_cancel _ _).symm
    rw [this, BitVec.toNat_add]
    simp only [BitVec.sub_add_cancel]
    have h8' : (8#64).toNat = 8 := rfl
    rw [h8']
    omega
  refine ⟨?_, fun h' ↦ ?_⟩
  · rw [Runtime.inRange_iff (by omega)]; omega
  · obtain ⟨-, hq⟩ := hok
    rcases hq with ⟨⟨-, -⟩, hmiss⟩ | ⟨⟨h2, -⟩, -⟩
    · have := hmiss r (.inr hr); omega
    · exact absurd h2 (by decide)

/-- **A leaf's copy check**: each of the `n` bytes from `0` of region `r` the leaf's newest writes
take from a load of region `r0` at the byte `off + i`. -/
def copyOk (S : SState) (r r0 off n : Nat) : Bool :=
  (List.range n).all fun i ↦ match findWrite r i S.mem with
    | some (.load r' o w, t) => r' == r0 && decide (t < w) && decide (w ≤ 8) && (o + t == off + i)
    | _ => false

omit [Host] in
theorem copyOk_spec {S : SState} {r r0 off n : Nat} (h : copyOk S r r0 off n = true) :
    ∀ i < n, ∃ o w t, findWrite r i S.mem = some (.load r0 o w, t) ∧ t < w ∧ w ≤ 8 ∧
      o + t = off + i := by
  intro i hi
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  split at h1
  · next r' o w t hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h1
    exact ⟨o, w, t, hf, h2, h3, h4⟩
  · exact absurd h1 (by simp)

omit [Host] in
/-- A local's byte is above `R`. -/
theorem local_above {hl : Bool} (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64}
    (hp : slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) : InRange c.R walkFrame p := by
  obtain ⟨r, hr, h1, h2⟩ := local_range hnw hp
  have hle := localRanges_le hl r hr
  have h8 : ∀ r ∈ localRanges hl, 8 ≤ r.1 := by cases hl <;> decide
  have h8r := h8 r hr
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  unfold NoWrap at hnw
  have hR8 : (c.R - 8#64).toNat + 8 = c.R.toNat := by
    have e : c.R - 8#64 + 8#64 = c.R := BitVec.sub_add_cancel _ _
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  rw [Runtime.inRange_iff (by omega)]; omega

omit [Host] in
/-- A slot's byte (`o ≥ 0`, `n` bytes inside the frame) is above `R`. -/
theorem slot_above (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (hle : o + 8 + n ≤ frameBytes)
    (hn : 0 < n) {p : BitVec 64} (hp : InRange (c.slot o) n p) : InRange c.R walkFrame p := by
  have := slot_range hnw hle hn hp
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  unfold NoWrap at hnw
  have hR8 : (c.R - 8#64).toNat + 8 = c.R.toNat := by
    have e : c.R - 8#64 + 8#64 = c.R := BitVec.sub_add_cancel _ _
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  rw [Runtime.inRange_iff (by omega)]; omega

/-- A byte above `R` is not the return address's (region `0`'s `[0, 8)`). -/
theorem not_leafW_ret {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64} (hp : InRange c.R walkFrame p) :
    ¬ LeafW c m ex ro ret [(0, 0, 8)] p := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  simp only [List.mem_singleton] at hq
  subst hq
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  unfold NoWrap at hnw
  have hR8 : (c.R - 8#64).toNat + 8 = c.R.toNat := by
    have e : c.R - 8#64 + 8#64 = c.R := BitVec.sub_add_cancel _ _
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  rw [Runtime.inRange_iff (by omega)] at hp
  omega

/-! ## Sub-ranges of a block -/

section
variable {b : BitVec 64} {N o n : Nat}
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

omit [Host] in
/-- A sub-range's base, in numbers. -/
theorem sub_toNat (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) :
    (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
  unfold NoWrap at hnw; exact toNat_add_of_lt (by omega)

omit [Host] in
theorem sub_noWrap (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) :
    NoWrap (b + BitVec.ofNat 64 o) n := by
  have := sub_toNat hnw hle hn
  unfold NoWrap at hnw ⊢; omega

omit [Host] in
theorem sub_apart (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) {a : BitVec 64} {k : Nat}
    (hap : Apart b N a k) : Apart (b + BitVec.ofNat 64 o) n a k := by
  have := sub_toNat hnw hle hn
  unfold Apart at hap ⊢; omega

omit [Host] in
theorem sub_mapped {d : DataMem} (hm : Mapped d b N) (hle : o + n ≤ N) :
    Mapped d (b + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm (o + i) (by omega)

end

/-! ## A leaf's word -/

omit [Host] in
/-- **A leaf's word**: where the leaf's newest writes to the `n` bytes at `o` of region `r` are
`v`'s low bytes, and `v` fits them, they hold `v`. -/
theorem wordAt_of_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r o n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) (hv : (v.eval env).toNat < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n (v.eval env).toNat := by
  have hB := hm.bytesAt_write hb hle hw
  refine ProverAsm.Runtime.wordAt_of_digits hv fun i hi ↦ ?_
  have := hB i (by simpa using hi)
  rw [this]
  simp [Hints.byteOf_eq']

/-! ## A call's arguments in the frame -/

/-- **A frame slot as a call's output** (`OutOk`): from the loop's state at `m0`, at the call's
entry `m` (RSP `R - 8`, memory kept), the slot's `n` bytes are data memory not wrapping, not the
runtime's nor a GOT slot's, apart from the call's stack. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.slotOut {m0 : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hk0 : Kept m0.dmem m.dmem) {o n : Nat}
    (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n) :
    SegWalk.OutOk s.σ m c.S (c.slot o) n := by
  have hnw := h.frame_noWrap
  obtain ⟨hS, hR⟩ := h.stackN
  have hF : frameBytes = 2696 := rfl
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have ht := slot_toNat hnw (o := o) (by omega)
  have inF : ∀ p, InRange (c.slot o) n p → InRange (c.R - 8#64) frameBytes p := fun p hp ↦ by
    have := slot_range hnw hle hn hp
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [Runtime.inRange_iff hnw']; omega
  have hstk : (rspOf m - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [hrsp, KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8]
  refine ⟨fun i hi ↦ ?_, ?_, ?_, fun l hl i hi hp ↦ h.held.got c.frameReg hFr l hl i hi (inF _ hp), ?_⟩
  · rw [c.slot_add]
    exact hk0 _ (h.held.mapped c.frameReg (by simp [Ctx.fixedRegs]) _ (by
      show o + 8 + i < frameBytes; omega))
  · unfold NoWrap at hnw ⊢; rw [ht]; omega
  · rintro p ⟨r, hr, hp⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact h.held.notOwned p ⟨c.frameReg, hFr, inF p hp⟩
  · unfold Apart; rw [ht, hstk]; omega

/-- **`Mem::conflict` and `Mem::spread`'s arguments** (`ErrArgs`): from the loop's state at `m0`,
the handler spilled frame bytes (`W0`, off what `Held` reads) and calls (RSP `R - 8`) with `out`
(RDI) the frame slot `oo` and the word `v` (RCX) at the slot `ov`, apart; the `Mem`'s program word
the plan's (`Held.prog`). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.errArgs {m0 : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hk0 : Kept m0.dmem m.dmem) {W0 : BitVec 64 → Prop}
    (hs0 : SameOutside m0.dmem m.dmem W0) (hW0 : ∀ p, W0 p → ¬ HeldReads c s p)
    {oo ov : Nat} (hrdi : reg m .rdi = c.slot oo) (hoo : oo + 8 + SegWalk.errBytes ≤ frameBytes)
    (hrcx : reg m .rcx = c.slot ov) (hov : ov + 8 + 24 ≤ frameBytes)
    (hap : oo + SegWalk.errBytes ≤ ov ∨ ov + 24 ≤ oo) {v : LeanVM.Parameters.E}
    (hv : SegWalk.WordE m.dmem (c.slot ov) v) :
    ErrArgs s.σ c.S c.ma s.hm s.mem s.tb v m := by
  have H := h.held
  have H1 : Held c s m.dmem := H.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ hW0 p hw hp
  have hnw := h.frame_noWrap
  obtain ⟨hS, hR⟩ := h.stackN
  have hF : frameBytes = 2696 := rfl
  have hE : SegWalk.errBytes = 104 := rfl
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have hFo : c.frameReg ∈ others c s := by simp [others]
  have hto := slot_toNat hnw (o := oo) (by omega)
  have htv := slot_toNat hnw (o := ov) (by omega)
  have hsl : ∀ o, c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := fun o ↦ by
    simpa using c.slot_add o 0
  -- A slot is apart from what the frame is apart from.
  have subAp : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → 0 < n → ∀ {a : BitVec 64} {k : Nat},
      Apart (c.R - 8#64) frameBytes a k → Apart (c.slot o) n a k := by
    intro o n hle hn a k hap'
    rw [hsl]; exact sub_apart hnw (by omega) hn hap'
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  obtain ⟨-, -, hcross⟩ := List.pairwise_append.1 (((regions_perm c s).pairwise_iff hsym).1 H.disj.2)
  have inF : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → 0 < n → ∀ p, InRange (c.slot o) n p →
      InRegions (s.regions c) p := fun hle hn p hp ↦ by
    have := slot_range hnw hle hn hp
    have hnw' := hnw
    unfold NoWrap at hnw'
    exact ⟨c.frameReg, hFr, by show InRange (c.R - 8#64) frameBytes p; rw [Runtime.inRange_iff hnw']; omega⟩
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have e8 : rspOf m - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  unfold ErrArgs
  rw [hrdi, hrcx]
  refine ⟨h.slotOut hrsp hk0 hoo (by decide), h.slotOut hrsp hk0 hov (by decide),
    fun r hr ↦ ⟨subAp hoo (by decide) (hcross _ hFo _ hr), subAp hov (by decide) (hcross _ hFo _ hr)⟩,
    fun r hr ↦ ?_, fun r hr ↦ ?_, fun hm0 ↦ ?_, ?_, ?_, ?_, hv, H1.errConstsAt hrsp,
    fun q ↦ c.K.reads q ∨ InRegions errConstRegions q, ⟨c.ph.program, H1.prog, fun d' hag ↦
      have hsh := c.K.shared_frame _ d' _ _ _ _ H1.shared fun q hq ↦ hag q (.inl hq)
      ⟨c.K.shared_sites _ _ _ _ _ hsh, fun q hq ↦ .inl (c.K.shared_sitesReads _ _ _ _ _ hsh q hq)⟩⟩,
    fun q hq ↦ .inr hq, fun q hq ↦ ?_⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    obtain ⟨hT, hTb⟩ := H.offTable _ hFr
    exact ⟨subAp hoo (by decide) hT, fun hb htb b hb' ↦ subAp hoo (by decide) (hTb hb htb b hb')⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    obtain ⟨hT, hTb⟩ := H.offTable _ hFr
    exact ⟨subAp hov (by decide) hT, fun hb htb b hb' ↦ subAp hov (by decide) (hTb hb htb b hb')⟩
  · have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := H1.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨-, -, -, -, hapE⟩ := H1.empty.1 s.hm.ctrl H1.mem.mem.links.hdr.ptr hmask
    exact (subAp hoo (by decide) (hapE _ hFr).symm).symm
  · unfold Apart; rw [hto, htv]; omega
  · -- The constants and the vtable's word are apart from the frame, so from its slot.
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    obtain ⟨hL, hFrob, hErr⟩ := H.consts _ hFr
    exact ⟨fun l hl ↦ (subAp hoo (by decide) (hL l hl).symm).symm,
      (subAp hoo (by decide) hFrob.symm).symm, (subAp hoo (by decide) hErr.symm).symm⟩
  · exact (subAp hoo (by decide) (H.vtable _ hFr).symm).symm
  rcases hq with hq | ⟨r, hr, hqr⟩
  rotate_left
  · -- A byte of the strings `ExecError::new` reads.
    obtain ⟨hnwr, hno, -, hTr, hstr⟩ := H.errConsts.2 r hr
    have hnwS : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
      unfold NoWrap; rw [KeccakGkr.toNat_sub_of_le hS]; omega
    have herr : InRegions errConstRegions q := ⟨r, hr, hqr⟩
    refine ⟨of_byte (P := fun p ↦ ¬ s.σ.own p) hno hqr,
      of_byte (P := fun q ↦ (m.dmem.get? q).isSome) (errBytesAt_mapped H1.errConsts.1 hr) hqr,
      fun ⟨r', hr', hq'⟩ ↦ H.err_off ((regions_perm c s).mem_iff.mpr (List.mem_append_right _ hr'))
        hq' herr,
      fun hin ↦ let ⟨r', hr', hq'⟩ := inF hoo (by decide) q hin; H.err_off hr' hq' herr,
      fun hin ↦ not_inRange_of_apart hstr hnwr hnwS hqr (by rw [e8] at hin; exact hin), ?_⟩
    rintro (hTq | ⟨hb, htb, b, hb', hqb⟩)
    · exact not_inRange_of_apart (hTr r List.mem_cons_self).1 hnwr H.table.2.1 hqr hTq
    · have ht := H.table
      unfold Hints.DlogTableAt at ht
      rw [htb] at ht
      exact not_inRange_of_apart ((hTr r List.mem_cons_self).2 hb htb b hb') hnwr
        (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb')) hqr hqb
  · obtain ⟨ho, hmap, hT, hst⟩ := H.readsOk q hq
    refine ⟨ho, by
      have := hk0 q hmap; exact this, fun hin ↦ H.reads q ?_ hq, fun hin ↦ H.reads q
        (inF hoo (by decide) q hin) hq, fun hin ↦ hst ?_, hT⟩
    · exact inRegions_mono (fun r hr ↦ (regions_perm c s).mem_iff.mpr (List.mem_append_right _ hr)) hin
    · show InRange _ _ q
      have hin' : InRange (rspOf m - BitVec.ofNat 64 c.S) (c.S + 8) q := hin
      rw [e8] at hin'
      exact inRange_mono (by omega) hin'

/-! ## A call on the `Mem` from a walk's leaf -/

omit [Host] in
/-- A call's new blocks: each an old one of the `Mem`'s or handed out. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemCallPost.eb_handed [Kraken.Labels]
    {rt : Runtime} {S : Nat} {σ : RtState} {ma : BitVec 64} {hm : MemHdrs}
    {x x' : ProverAsm.Model.Execute.Mem GPow} {tb : Option Hints.GPowHdr} {W : BitVec 64 → Prop}
    {eb : List Region} {ret : MemHdrs → MachineData → Prop} {m m' : MachineData}
    (h : MemCallPost rt S σ ma hm x tb x' W eb ret m m') :
    ∃ σ' : RtState, ∀ b ∈ eb, b ∈ hm.blocks x ∨ Handed S σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2 := by
  obtain ⟨_, σ', hm', tb', _, _, _, _, _, _, _, hhd, _, _⟩ := h
  exact ⟨σ', fun b hb ↦ hhd b (List.mem_append_right _ hb)⟩

omit [Host] in
/-- A call's result, weakened. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemCallPost.ret_mono [Kraken.Labels]
    {rt : Runtime} {S : Nat} {σ : RtState} {ma : BitVec 64} {hm : MemHdrs}
    {x x' : ProverAsm.Model.Execute.Mem GPow} {tb : Option Hints.GPowHdr} {W : BitVec 64 → Prop}
    {eb : List Region} {ret ret2 : MemHdrs → MachineData → Prop} {m m' : MachineData}
    (h : MemCallPost rt S σ ma hm x tb x' W eb ret m m')
    (hr : ∀ hm' m', ret hm' m' → ret2 hm' m') : MemCallPost rt S σ ma hm x tb x' W eb ret2 m m' := by
  obtain ⟨hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, hr _ _ h10⟩

/-- **A walk's call leaf on the `Mem`**: from the loop's state `s` at `m`, a leaf (RSP `R - 8`, its
writes `lim` spills and the return address, `frameFree`) that calls a callee whose contract
(`SpecAt`) takes `MemCallPre` (and what `hP` adds) to `MemCallPost` into some `x'` with new
blocks `eb` (the result `ret' x' eb`), writing `Wc` frame
bytes off what `Held` reads and the fixed locals. At the return, the loop holds the callee's state,
a step from `m`, the call's result, the frame above `R` kept but `Wc`, the locals kept by the leaf;
or a stop. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.memCall_leaf {k : Nat} (h : On c s L m)
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo)
    {S : SState} {st1 : MachineState} (hm1 : Match (c.env m ex ro ret) S st1.data)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) {hl : Bool} (hok : frameFree hl ro lim = true) {l : Label}
    {i : Nat}
    (hpc : Stop.Ok (c.env m ex ro ret) k st1 (.call l i)) {P : Prop} {Stp : MachineState → Prop}
    {Q : MachineData → Prop} (hspec : SpecAt (Kraken.label! l) st1.data P Stp Q)
    (hP : MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb st1.data → P)
    {Wc : BitVec 64 → Prop}
    {ret' : ProverAsm.Model.Execute.Mem GPow → List Region → MemHdrs → MachineData → Prop}
    (hQ : ∀ m', Q m' → ∃ (x' : ProverAsm.Model.Execute.Mem GPow) (eb : List Region),
      MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' Wc eb (ret' x' eb) st1.data m')
    (hWc : ∀ p, Wc p → InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    (hbaby : BabyBlocksPos) {R : MachineState → Prop}
    (hstop : ∀ st, Stp st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) →
      ∀ (x' : ProverAsm.Model.Execute.Mem GPow) (eb : List Region)
        (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
      Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } eb m st2.data →
      ret' x' eb hm' st2.data → KeepsLocals c hl m st1.data → SavedRegs st1.data st2.data →
      (∀ p, InRange c.R walkFrame p → ¬ Wc p → st2.data.dmem.get? p = st1.data.dmem.get? p) →
      SameOutside m.dmem st1.data.dmem (LeafW c m ex ro ret lim) →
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
  refine hspec.leaf hpc (hP hpre) (fun st2 hpc2 hrsp2 hQ2 ↦ ?_) hstop
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  obtain ⟨x', eb, hpost⟩ := hQ _ hQ2
  have hsv : SavedRegs st1.data st2.data := by
    obtain ⟨-, σ'', hm'', tb'', hrp, -⟩ := hpost
    exact hrp.1.savedRegs
  obtain ⟨σ', hm', tb', hon, hstep, hret, hfr⟩ :=
    h.of_memCall hrsp hk hs hW hpost hWc hrsp2' hbaby
  exact cont st2 hpc2 x' eb σ' hm' tb' hon hstep hret hkeep hsv hfr hs

/-! ## A handler's walk from a later machine -/

/-- **A later machine matches `handlerS`** (`On.handler_match`): from the loop at `m`, at `m'`
with RSP `R` and the fixed locals kept. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.handler_match_at [Kraken.Labels] (h : On c s L m)
    {m' : MachineData} (hrsp : rspOf m' = c.R) (hsl : KeepsSlots c m m') {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {regs : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)}
    {labs : List (Label × Nat)} {bd : List (Sym × Nat)}
    (hlabs : ∀ l ∈ labs, (c.env m' ex ro ret).base l.2 = (Kraken.label! l.1).toBitVec)
    (hbd : ∀ q ∈ bd, (q.1.eval (c.env m' ex ro ret)).toNat < q.2)
    (hregs : ∀ p ∈ regs, m'.regs.get64 p.1 = p.2.eval (c.env m' ex ro ret))
    (hws : ∀ w ∈ ws, ∀ i < w.n,
      m'.dmem.get? ((c.env m' ex ro ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.env m' ex ro ret)) i))
    (hal : ∀ p ∈ al, p.1.eval (c.env m' ex ro ret) =
      (c.env m' ex ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) :
    Match (c.env m' ex ro ret) (handlerS (ex.map (·.2)) ro regs ws al labs bd) m' := by
  have hb : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r → (c.env m' ex ro ret).base j = r.1 :=
    fun hj ↦ Env.base_eq (c.env_base_fixed m' ex ro ret hj)
  have hp : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r → ∀ n : Nat,
      (Sym.ptr j (n : Int)).eval (c.env m' ex ro ret) = r.1 + BitVec.ofNat 64 n :=
    fun hj n ↦ eval_ptr (c.env_base_fixed m' ex ro ret hj) n
  have hregs' : AllOf (fun p : Reg64 × Sym ↦ m'.regs.get64 p.1 = p.2.eval (c.env m' ex ro ret))
      ((.rsp, .ptr 0 8) :: regs) := by
    refine ⟨?_, allOf_forall hregs⟩
    show rspOf m' = Sym.eval _ (Sym.ptr 0 ((8 : Nat) : Int))
    rw [hp c.fixedRegs_frame 8, hrsp]
    exact (BitVec.sub_add_cancel _ _).symm
  refine { match_ofMachine_ro (ro := ro) (sregions := fixedSizes ++ ex.map (·.2)) (labels := labs)
      (bounds := bd) ?_ hregs' (allOf_forall hlabs) (allOf_forall hbd) (allOf_forall hal) with known := ?_ }
  · show RegionsOk ((c.fixedRegs ++ ex).map (·.2)) (c.fixedRegs ++ ex)
    exact regionsOk_snd _
  · intro w hw i hi
    rcases List.mem_append.mp hw with hw | hw
    · have hs : ∀ {o v : Nat} {x : BitVec 64}, (o, 8, v) ∈ slotWords c s L → x.toNat = v →
          ∀ i < 8, m'.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i) :=
        fun hw hx i hi ↦ slot_byte ((h.slot hw).of_agree fun i hi ↦
          hsl _ (.inl ⟨_, slotWords_offs _ hw, Hints.inRange_off0 hi⟩)) hx hi
      have hw0 : (c.env m' ex ro ret).base 0 = c.R - 8#64 := hb c.fixedRegs_frame
      have hv : ∀ {j : Nat} {r : Region} (o : Int), c.fixedRegs[j]? = some r →
          ((Sym.ptr j o).eval (c.env m' ex ro ret)).toNat = (r.1 + BitVec.ofInt 64 o).toNat :=
        fun o hj ↦ by
          show ((c.env m' ex ro ret).base _ + BitVec.ofInt 64 o).toNat = _
          rw [hb hj]
      simp only [loopWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only at hi ⊢ <;> rw [hw0]
      · exact hs (o := 8) (v := c.ma.toNat) (by simp [slotWords]) ((hv 0 rfl).trans (by simp)) i hi
      · exact hs (o := 24) (v := c.res.toNat) (by simp [slotWords]) ((hv 0 rfl).trans (by simp)) i hi
      · exact hs (o := 704) (v := (c.ma + 48#64).toNat) (by simp [slotWords]) ((hv 48 rfl).trans rfl) i hi
      · exact hs (o := 1224) (v := (c.ma + 24#64).toNat) (by simp [slotWords]) ((hv 24 rfl).trans rfl) i hi
      · exact hs (o := 1360) (v := (c.ma + 72#64).toNat) (by simp [slotWords]) ((hv 72 rfl).trans rfl) i hi
      · exact hs (o := 984) (v := c.ra.toNat) (by simp [slotWords]) ((hv 0 rfl).trans (by simp)) i hi
      · exact hs (o := 2096) (v := (c.ra + 48#64).toNat) (by simp [slotWords]) ((hv 48 rfl).trans rfl) i hi
      · exact hs (o := 1424) (v := c.la.toNat) (by simp [slotWords]) ((hv 0 rfl).trans (by simp)) i hi
      · exact hs (o := 1384) (v := 2 ^ 64 - 1) (by simp [slotWords])
          (by rw [Sym.eval, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by norm_num)) i hi
      · exact hs (o := 2088) (v := 2 ^ 60 - 1) (by simp [slotWords])
          (by rw [Sym.eval, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by norm_num)) i hi
    · exact hws w hw i hi


/-! ## A call's new blocks -/

/-- **A block a call hands out is none of the other blocks**: from `Held` at the call's entry, a
block (not empty) that was one of the `Mem`'s, or whose first byte was the runtime's, unmapped or
in a `Mem` block, is not among the blocks besides the `Mem`'s. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.not_other {d : DataMem} (H : Held c s d)
    {b : Region} (hpos : 0 < b.2)
    (hsrc : b ∈ s.hm.blocks s.mem ∨ s.σ.own (b.1 + BitVec.ofNat 64 0) ∨
      (d.get? (b.1 + BitVec.ofNat 64 0)).isNone ∨ InRegions (s.hm.blocks s.mem) (b.1 + BitVec.ofNat 64 0)) :
    b ∉ s.otherBlocks := by
  intro hbo
  have hbs : b ∈ s.blocks := by rw [LS.blocks_eq]; exact List.mem_append_right _ hbo
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  obtain ⟨-, -, hcross⟩ := List.pairwise_append.1 (((regions_perm c s).pairwise_iff hsym).1 H.disj.2)
  have hbO : b ∈ others c s := List.mem_append_right _ hbo
  have h0 : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := Hints.inRange_off0 hpos
  obtain ⟨-, hmap, hnw⟩ := H.live b hbs
  rcases hsrc with hm | ho | hu | ⟨r, hr, hp⟩
  · have h1 := hcross b hbO b (List.mem_cons_of_mem _ hm)
    unfold Apart at h1
    omega
  · exact H.notOwned _ ⟨b, List.mem_append_right _ hbs, h0⟩ ho
  · exact KeccakGkr.not_isNone_of_isSome (hmap 0 hpos) hu
  · have hrs : r ∈ s.blocks := LS.mem_blocks.1 hr
    exact not_inRange_of_apart (hcross b hbO r (List.mem_cons_of_mem _ hr)) hnw
      (H.live r hrs).2.2 h0 hp

/-- **A call's error blocks are new**: blocks the call handed out (`Handed` from `m`) or of the
`Mem`'s, none of its new blocks, are none of the loop's blocks after it. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.fresh_of_call {d : DataMem} (H : Held c s d)
    {eb : List Region} (hpos : ∀ b ∈ eb, 0 < b.2) {S : Nat} {σ' : RtState} {m m' : MachineData}
    (hd : m.dmem = d)
    (hhd : ∀ b ∈ eb, b ∈ s.hm.blocks s.mem ∨
      Handed S s.σ σ' (InRegions (s.hm.blocks s.mem)) m m' b.1 b.2)
    {x' : ProverAsm.Model.Execute.Mem GPow} {hm' : MemHdrs} (hnot : ∀ b ∈ eb, b ∉ hm'.blocks x') :
    ∀ b ∈ eb, b ∉ ({ s with mem := x', hm := hm' } : LS).blocks := by
  intro b hb hin
  rw [LS.blocks_eq, List.mem_append] at hin
  rcases hin with hin | hin
  · exact hnot b hb hin
  · refine H.not_other (hpos b hb) ?_ hin
    rcases hhd b hb with h | h
    · exact .inl h
    · rcases ((h.2.2 0 (hpos b hb)).1) with h1 | h1 | h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl (hd ▸ h1)))
      · exact .inr (.inr (.inr h1))

/-! ## The error exit -/

/-- **An op handler's error exit** (`OpPost`'s third branch), the fixed locals kept: at
`.LBB484_1099` (7658), the loop at some `s'` with a `Step` from `m0` handing out `eb`, the error
at the result owning `eb`, `runOp` failing. -/
def OpErr (c : Ctx) (k : Nat) (s : LS) (L : Nat) (op : Op) (m0 : MachineData)
    (st : MachineState) : Prop :=
  KeepsSlots c m0 st.data ∧ st.pc = Host.addrOf (k + 7658) ∧
    ∃ (s' : LS) (eb : List Region) (f : ProverAsm.Model.Execute.Fault),
      On c s' L st.data ∧ Step c s s' eb m0 st.data ∧ ErrFor c st.data.dmem eb (SegWalk.faultTag f) ∧
      (∀ b ∈ eb, b ∉ s'.blocks) ∧ ProverAsm.Model.Execute.runOp c.plan s.ks s.mem s.r op = .error f

end

end ProverX64V3Clmul.Execute.WalkMem.E3
