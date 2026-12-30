module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Keep
public import ProverX64V3Clmul.Execute.SegWalk.RowIn
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# `walk::<Segment>`'s loop: from its state to the symbolic executor and back (x86-64)

A piece of the loop walks the code (`sym_walk`, `walk_then`) in the environment of the machine at
its start (`Ctx.env`, `LoopEnv.env`), whose first five regions are the loop's (`Ctx.loopRegs`):

| region | what | bytes |
|---|---|---|
| `0` | the frame, from `R - 8` (a callee's return slot): a frame slot `o` is its byte `o + 8` | `2808` |
| `1` | the result | `walkResBytes` |
| `2` | the `Run` (its placeholders) | `runBytes` |
| `3` | the `Vec<Lanes>`'s header | `24` |
| `4` | the segment | `segBytes` |

then the piece's own (`ex`). The walks' symbolic state (`handlerS`) has RSP `.ptr 0 8` and knows
the frame's pointers and constants (`loopWords`).

- `On.env_wf`, `On.handler_match`: the environment is well formed, the machine matches;
- `On.leaf`, `On.leafS`: a leaf whose writes lie in the frame, off what the loop's state reads there
  (`frameFree`), is at the loop's state again, the run a `Step`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (inRange_off inRange_off0 inRange_sub)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.LoopEnv (allOf_forall)

@[expose] public section

/-- The loop's regions in a piece's environment: the fixed ones, the segment. -/
def Ctx.loopRegs (c : Ctx) : List Region := c.fixedRegs ++ [(c.sa, segBytes)]

/-- Their sizes. -/
def loopSizes : List Nat := [frameRegBytes, walkResBytes, runBytes, 24, segBytes]

/-- **The frame's words a piece's walk knows**, as `Write`s of region 0 (a slot `o` at `o + 8`):
the segment (`0`), its cache (`496`), its pending counts (`176`) and fixups (`488`), the result
(`16`), the `Vec<Lanes>` (`1328`), the `Run` (`1824`) and its rows (`1816`), the profile's `None`
(`1120`), `2^60 - 1` (`1808`). -/
def loopWords : List Write :=
  [⟨0, 8, 8, .ptr 4 0⟩, ⟨0, 504, 8, .ptr 4 192⟩, ⟨0, 184, 8, .ptr 4 48⟩, ⟨0, 496, 8, .ptr 4 24⟩,
    ⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 1336, 8, .ptr 3 0⟩, ⟨0, 1832, 8, .ptr 2 0⟩, ⟨0, 1824, 8, .ptr 2 48⟩,
    ⟨0, 1128, 8, .lit (2 ^ 64 - 1)⟩, ⟨0, 1816, 8, .lit (2 ^ 60 - 1)⟩]

/-- **A piece's environment** at `m`: the loop's regions, then `ex`. -/
def Ctx.env [Kraken.Labels] (c : Ctx) (m : MachineData) (ex : List Region) (ro : List Nat)
    (ret : BitVec 64) : Env :=
  LoopEnv.env m c.loopRegs ex ro ret

/-- **A piece's symbolic state at its start**: the loop's regions and `ex` (sizes), RSP `.ptr 0 8`,
the registers `regs`, the words `loopWords` and `ws`, the aliases, labels and bounds. -/
def handlerS (ex : List Nat) (ro : List Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (labs : List (Label × Nat) := [])
    (bd : List (Sym × Nat) := []) : SState :=
  LoopEnv.state loopSizes loopWords ex ro regs ws al labs bd

/-- **The ranges of region 0 a piece keeps** (a slot `o` at `o + 8`): the fixed locals
(`slotBytes`), `fp`, `next_free`, the rows' headers (`heldFrame`), and with `st` the step count. -/
def keepRanges (st : Bool) : List (Nat × Nat) :=
  slotOffs.map (fun w ↦ (w.1 + 8, w.2)) ++
    [(1400, 4), (1096, 4), (1848, 8), (1464, 8), (1840, 8), (2752, 56)] ++
    [(132, 4), (532, 4), (1160, 160), (1432, 32)] ++ (if st then [(1392, 8)] else [])

/-- **A leaf's writes are the piece's frame writes**: the frame is not read-only; each range of
`lim` is in region `0`, inside the frame, and misses `keepRanges st`. -/
def frameFree (st : Bool) (ro : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  !ro.contains 0 && lim.all fun q ↦
    q.1 == 0 && decide (q.2.2 ≤ frameRegBytes) &&
      (keepRanges st).all fun r ↦ decide (q.2.2 ≤ r.1) || decide (r.1 + r.2 ≤ q.2.1)

/-- The bytes a walk's leaf wrote, by its ranges `lim` of the environment's regions. -/
def limW (env : Env) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ lim, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ p.toNat ∧
    p.toNat < b.toNat + q.2.2

end

public section

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {m m' : MachineData}

omit [Kraken.Labels] in
theorem Ctx.loopRegs_sizes (c : Ctx) : c.loopRegs.map (·.2) = loopSizes := rfl

omit [Kraken.Labels] in
theorem Ctx.loopRegs_frame (c : Ctx) : c.loopRegs[0]? = some (c.R - 8#64, frameRegBytes) := rfl

omit [Kraken.Labels] in
/-- The loop's regions in a piece's environment are the first of the state's. -/
theorem Ctx.loopRegs_sublist (c : Ctx) (s : LS) : List.Sublist c.loopRegs (s.regions c) := by
  unfold Ctx.loopRegs LS.regions
  rw [List.append_assoc]
  exact List.Sublist.append_left
    (List.singleton_sublist.mpr (List.mem_append_left _ List.mem_cons_self)) _

omit [Kraken.Labels] in
/-- The loop's regions are not empty. -/
theorem Ctx.loopRegs_pos (c : Ctx) : ∀ r ∈ c.loopRegs, 0 < r.2 := by
  intro r hr
  simp only [Ctx.loopRegs, Ctx.fixedRegs, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | rfl <;> dsimp only [frameReg] <;> decide

omit [Kraken.Labels] in
/-- The loop's regions in a piece's environment are among those the shared reads keep off. -/
theorem Ctx.loopRegs_own (c : Ctx) (s : LS) : ∀ r ∈ c.loopRegs, r ∈ s.ownRegions c := by
  intro r hr
  simp only [Ctx.loopRegs, List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · simp [LS.ownRegions, hr]
  · simp [LS.ownRegions]

/-- The loop's regions: data memory, not wrapping. -/
theorem On.loop_ok (h : On c s m) : ∀ r ∈ c.loopRegs, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
  intro r hr
  refine ⟨?_, h.held.disj.1 r ((c.loopRegs_sublist s).subset hr)⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact h.held.mapped r hr
  · rw [List.mem_singleton] at hr
    subst hr
    exact h.on.held.mapped _ List.mem_cons_self

/-- Two of the loop's regions at distinct indices are apart. -/
theorem On.loop_apart (h : On c s m) {i j : Nat} {a b : Region} (hij : i ≠ j)
    (ha : c.loopRegs[i]? = some a) (hb : c.loopRegs[j]? = some b) : Apart a.1 a.2 b.1 b.2 := by
  have hp' := List.Pairwise.sublist (c.loopRegs_sublist s) h.held.disj.2
  rw [List.pairwise_iff_getElem] at hp'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact hp' i j hi hj hlt
  · exact (hp' j i hj hi hlt).symm

/-- **The environment is well formed**, given the extra regions: data memory not wrapping, apart
from the loop's regions, and apart from each other unless both are read-only (`5 + j`). -/
theorem On.env_wf (h : On c s m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hex : ∀ e ∈ ex, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hfx : ∀ e ∈ ex, ∀ r ∈ c.loopRegs, Apart e.1 e.2 r.1 r.2)
    (hpair : ∀ j j' e e', j ≠ j' → (5 + j ∉ ro ∨ 5 + j' ∉ ro) → ex[j]? = some e →
      ex[j']? = some e' → Apart e.1 e.2 e'.1 e'.2) :
    (c.env m ex ro ret).WFRo :=
  LoopEnv.env_wf h.loop_ok (fun _ _ _ _ hij ha hb ↦ h.loop_apart hij ha hb) hex hfx hpair

/-- **A range of the plan's in a piece's environment**: data memory, not wrapping, apart from the
loop's regions. -/
theorem Held.planRange_ex {d : DataMem} (H : Held c s d) {q : Region} (hq : PlanRange c q)
    (hq0 : 0 < q.2) : Mapped d q.1 q.2 ∧ NoWrap q.1 q.2 ∧ ∀ r ∈ c.loopRegs, Apart q.1 q.2 r.1 r.2 := by
  obtain ⟨hnw, hr⟩ := H.planReads q hq
  refine ⟨fun j hj ↦ (H.readsOk _ (hr j hj)).2.1, hnw, fun r hrm ↦ ?_⟩
  have hrs : r ∈ s.regions c := (c.loopRegs_sublist s).subset hrm
  exact LoopEnv.apart_of_forall hnw (H.disj.1 r hrs) hq0 (c.loopRegs_pos r hrm)
    fun j hj hin ↦ H.reads _ ⟨r, c.loopRegs_own s r hrm, hin⟩ (hr j hj)

/-- A region's base in the environment. -/
theorem Ctx.env_base {ex : List Region} {ro : List Nat} {ret : BitVec 64} {j : Nat} {r : Region}
    (hj : c.loopRegs[j]? = some r) : (c.env m ex ro ret).base j = r.1 :=
  LoopEnv.env_base hj

/-- An extra region's base in the environment. -/
theorem Ctx.env_base_ex {ex : List Region} {ro : List Nat} {ret : BitVec 64} {j n : Nat} {r : Region}
    (hj : ex[j]? = some r) (hn : n = 5 + j := by rfl) : (c.env m ex ro ret).base n = r.1 := by
  subst hn
  refine Env.base_eq (n := r.2) ?_
  change (c.loopRegs ++ ex)[5 + j]? = some (r.1, r.2)
  rw [List.getElem?_append_right (by simp [Ctx.loopRegs, Ctx.fixedRegs]),
    show 5 + j - c.loopRegs.length = j by simp [Ctx.loopRegs, Ctx.fixedRegs], hj]

omit [Kraken.Labels] in
/-- A slot, as the frame region's byte. -/
theorem Ctx.slot_eq (c : Ctx) (o : Nat) : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := by
  unfold Ctx.slot
  rw [BitVec.ofNat_add]
  abel

/-- The slots' words of `On`. -/
theorem On.slot (h : On c s m) {w : Nat × Nat × Nat} (hw : w ∈ slotWords c s) :
    WordAt m.dmem (c.slot w.1) w.2.1 w.2.2 :=
  h.slots.1 w hw

/-- **The machine at a piece's start matches `handlerS`**, given the extra registers, words,
aliases, labels and bounds. -/
theorem On.handler_match (h : On c s m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {regs : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)}
    {labs : List (Label × Nat)} {bd : List (Sym × Nat)}
    (hlabs : ∀ l ∈ labs, (c.env m ex ro ret).base l.2 = (Kraken.label! l.1).toBitVec)
    (hbd : ∀ q ∈ bd, (q.1.eval (c.env m ex ro ret)).toNat < q.2)
    (hregs : ∀ p ∈ regs, m.regs.get64 p.1 = p.2.eval (c.env m ex ro ret))
    (hws : ∀ w ∈ ws, ∀ i < w.n,
      m.dmem.get? ((c.env m ex ro ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.env m ex ro ret)) i))
    (hal : ∀ p ∈ al, p.1.eval (c.env m ex ro ret) =
      (c.env m ex ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) :
    Match (c.env m ex ro ret) (handlerS (ex.map (·.2)) ro regs ws al labs bd) m := by
  have hb0 : (c.env m ex ro ret).base 0 = c.R - 8#64 := c.env_base c.loopRegs_frame
  have hp : ∀ {j : Nat} {r : Region}, c.loopRegs[j]? = some r → ∀ n : Nat,
      (Sym.ptr j (n : Int)).eval (c.env m ex ro ret) = r.1 + BitVec.ofNat 64 n :=
    fun hj n ↦ LoopEnv.env_ptr hj n
  refine LoopEnv.env_match c.loopRegs_sizes.symm c.loopRegs_frame
    (by rw [h.rsp]; exact (BitVec.sub_add_cancel _ _).symm) ?_ hlabs hbd hregs hws hal
  intro w hw i hi
  have hs : ∀ {o v : Nat} {x : BitVec 64}, (o, 8, v) ∈ slotWords c s → x.toNat = v →
      ∀ i < 8, m.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i) :=
    fun {o _ _} hw hx i hi ↦ by
      have := LoopEnv.known_of_wordAt (b := c.R - 8#64) (o := o + 8)
        (by rw [c.slot_eq]; exact h.slot hw) hx hi
      exact this
  have hv : ∀ {j : Nat} {r : Region} (o : Nat), c.loopRegs[j]? = some r →
      ((Sym.ptr j (o : Int)).eval (c.env m ex ro ret)).toNat = (r.1 + BitVec.ofNat 64 o).toNat :=
    fun o hj ↦ by rw [hp hj o]
  simp only [loopWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hi ⊢ <;>
    rw [show (LoopEnv.env m c.loopRegs ex ro ret).base 0 = c.R - 8#64 from hb0]
  · exact hs (o := 0) (v := c.sa.toNat) (by simp [slotWords])
      ((hv (j := 4) 0 rfl).trans (by simp)) i hi
  · exact hs (o := 496) (v := (c.sa + 192#64).toNat) (by simp [slotWords]) (hv (j := 4) 192 rfl) i hi
  · exact hs (o := 176) (v := (c.sa + 48#64).toNat) (by simp [slotWords]) (hv (j := 4) 48 rfl) i hi
  · exact hs (o := 488) (v := (c.sa + 24#64).toNat) (by simp [slotWords]) (hv (j := 4) 24 rfl) i hi
  · exact hs (o := 16) (v := c.res.toNat) (by simp [slotWords])
      ((hv (j := 1) 0 rfl).trans (by simp)) i hi
  · exact hs (o := 1328) (v := c.la.toNat) (by simp [slotWords])
      ((hv (j := 3) 0 rfl).trans (by simp)) i hi
  · exact hs (o := 1824) (v := c.ra.toNat) (by simp [slotWords])
      ((hv (j := 2) 0 rfl).trans (by simp)) i hi
  · exact hs (o := 1816) (v := (c.ra + 48#64).toNat) (by simp [slotWords]) (hv (j := 2) 48 rfl) i hi
  · exact hs (o := 1120) (v := 2 ^ 64 - 1) (by simp [slotWords])
      (by rw [Sym.eval, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by norm_num)) i hi
  · exact hs (o := 1808) (v := 2 ^ 60 - 1) (by simp [slotWords])
      (by rw [Sym.eval, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by norm_num)) i hi


/-! ## The frame's words across a leaf -/

/-- **A slot a leaf wrote**: its 8 bytes the newest write's, the value `v`. -/
theorem slot_written {env : Env} {S : SState}
    (hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes)) (hm : Match env S m')
    {o : Nat} {v : Sym} (hfw : ∀ j < 8, findWrite 0 (o + 8 + j) S.mem = some (v, j))
    (ho : o + 16 ≤ frameRegBytes) : WordAt m'.dmem (c.slot o) 8 (v.eval env).toNat := by
  have hb := hm.bytesAt_write hr0 (o := o + 8) (n := 8) (by omega) hfw
  rw [c.slot_eq] at hb
  exact ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf hb

omit [Kraken.Labels] in
/-- **A slot a leaf did not write**: the leaf's write ranges, all in region 0, miss it. -/
theorem slot_kept {env : Env} (hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes))
    {lim : List (Nat × Nat × Nat)} (hs : SameOutside m.dmem m'.dmem (limW env lim))
    {o n v : Nat} (hlim : lim.all (fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ o + 8) ||
      decide (o + 8 + n ≤ q.2.1))) = true) (ho : o + 8 + n ≤ frameRegBytes)
    (hnw : NoWrap (c.R - 8#64) frameRegBytes) (h : WordAt m.dmem (c.slot o) n v) :
    WordAt m'.dmem (c.slot o) n v := by
  refine h.of_agree fun i hi ↦ hs _ ?_
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hq' := List.all_eq_true.mp hlim q hq
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq'
  obtain ⟨hq0, hq1⟩ := hq'
  rw [hq0, hr0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hF : frameRegBytes = 2808 := rfl
  unfold NoWrap at hnw
  rw [hF] at hnw ho
  have hta : (c.slot o + BitVec.ofNat 64 i).toNat = (c.R - 8#64).toNat + (o + 8 + i) := by
    rw [← c.slot_eq, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := o + 8 + i) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hta] at h1 h2
  omega

/-! ## A leaf that wrote the frame -/

omit [Kraken.Labels] in
/-- A byte of the slot `o`'s `n` bytes is region `0`'s, at the offsets `[o + 8, o + 8 + n)`. -/
theorem slot_range (hnw : NoWrap (c.R - 8#64) frameRegBytes) {o n : Nat}
    (hle : o + 8 + n ≤ frameRegBytes) (hn : 0 < n) {p : BitVec 64} (h : InRange (c.slot o) n p) :
    (c.R - 8#64).toNat + (o + 8) ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (o + 8) + n := by
  have hF : frameRegBytes = 2808 := rfl
  unfold NoWrap at hnw
  rw [hF] at hnw hle
  have hta : (c.slot o).toNat = (c.R - 8#64).toNat + (o + 8) := by
    rw [← c.slot_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o + 8) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hta]; omega), hta] at h
  exact h

omit [Kraken.Labels] in
/-- **A byte a piece keeps is in a range of `keepRanges`.** -/
theorem keep_range (hnw : NoWrap (c.R - 8#64) frameRegBytes) {st : Bool} {p : BitVec 64}
    (hp : slotBytes c p ∨ heldFrame c p ∨ (st ∧ InRange (c.slot 1384) 8 p)) :
    ∃ r ∈ keepRanges st, (c.R - 8#64).toNat + r.1 ≤ p.toNat ∧
      p.toNat < (c.R - 8#64).toNat + r.1 + r.2 := by
  have hle : ∀ w ∈ slotOffs, w.1 + 8 + w.2 ≤ frameRegBytes ∧ 0 < w.2 := by decide
  rcases hp with ((⟨w, hw, h⟩ | h | h | h | h | h | h) | (h | h | h | h) | ⟨hst, h⟩)
  · refine ⟨(w.1 + 8, w.2), ?_, slot_range hnw (hle w hw).1 (hle w hw).2 h⟩
    simp only [keepRanges, List.mem_append]
    exact .inl (.inl (.inl (List.mem_map_of_mem hw)))
  · exact ⟨(1400, 4), by simp [keepRanges], slot_range (o := 1392) hnw (by decide) (by decide) h⟩
  · exact ⟨(1096, 4), by simp [keepRanges], slot_range (o := 1088) hnw (by decide) (by decide) h⟩
  · exact ⟨(1848, 8), by simp [keepRanges], slot_range (o := 1840) hnw (by decide) (by decide) h⟩
  · exact ⟨(1464, 8), by simp [keepRanges], slot_range (o := 1456) hnw (by decide) (by decide) h⟩
  · exact ⟨(1840, 8), by simp [keepRanges], slot_range (o := 1832) hnw (by decide) (by decide) h⟩
  · exact ⟨(2752, 56), by simp [keepRanges], slot_range (o := 2744) hnw (by decide) (by decide) h⟩
  · exact ⟨(132, 4), by simp [keepRanges], slot_range (o := 124) hnw (by decide) (by decide) h⟩
  · exact ⟨(532, 4), by simp [keepRanges], slot_range (o := 524) hnw (by decide) (by decide) h⟩
  · exact ⟨(1160, 160), by simp [keepRanges], slot_range (o := 1152) hnw (by decide) (by decide) h⟩
  · exact ⟨(1432, 32), by simp [keepRanges], slot_range (o := 1424) hnw (by decide) (by decide) h⟩
  · subst hst
    exact ⟨(1392, 8), by simp [keepRanges], slot_range (o := 1384) hnw (by decide) (by decide) h⟩

/-- **A piece's frame writes are safe**: a byte of a range of `lim` that `frameFree st` passes is
the frame's, and misses the fixed locals, what `Held` reads there, and with `st` the step
count. -/
theorem On.frameFree_ok (h : On c s m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} {st : Bool} (hok : frameFree st ro lim = true) :
    ∀ p, limW (c.env m ex ro ret) lim p →
      c.inFrame p ∧ ¬ (slotBytes c p ∨ heldFrame c p ∨ (st ∧ InRange (c.slot 1384) 8 p)) := by
  have hnw : NoWrap (c.R - 8#64) frameRegBytes := (h.loop_ok _ (List.mem_append_left _
    List.mem_cons_self)).2
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameRegBytes) := rfl
  simp only [frameFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨-, hall⟩ := hok
  rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨⟨hq0, hqF⟩, hmiss⟩ := hall q hq
  rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw' := hnw
  unfold NoWrap at hnw'
  refine ⟨show InRange (c.R - 8#64) frameRegBytes p by
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']; omega, fun hp ↦ ?_⟩
  obtain ⟨r, hr, h3, h4⟩ := keep_range hnw hp
  have := hmiss r hr
  omega

/-- **Memory kept off the frame keeps the rows.** -/
theorem On.rowsOld (h : On c s m) (hag : ∀ p, ¬ c.inFrame p → m'.dmem.get? p = m.dmem.get? p) :
    RowsOld m.dmem m'.dmem s.rs s.rs :=
  .of_bytes h.held.rows.tables fun p ⟨_, hb, hin⟩ ↦ hag p fun hp ↦
    h.held.frame_apart (.inr (LS.rows_blocks hb)) hp hin

/-- **A walk's leaf that wrote the frame keeps the rows.** -/
theorem On.leaf_rows (h : On c s m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {b : Bool}
    (hok : frameFree b ro lim = true) : RowsOld m.dmem m'.dmem s.rs s.rs :=
  h.rowsOld fun p hp ↦ hm.sameOutside_within hwf hw p fun hw' ↦
    hp (h.frameFree_ok (ex := ex) (ret := ret) hok p hw').1

/-- **A walk's leaf that wrote the frame, the step count `n` in its slot**: from the loop's state
`s` at `m`, a machine `m'` the leaf's state `S` describes, RSP `R` (`.ptr 0 8`), R15 kept, whose
writes lie in `lim` (`writesWithin`), which `frameFree false` passes, is at the loop's state with
`n` steps, and the run is a step to it. -/
theorem On.leafS (h : On c s m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hr15 : S.reg .r15 = some (.reg .r15))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : frameFree false ro lim = true) {n : Nat} (hst : WordAt m'.dmem (c.slot 1384) 8 n) :
    On c (s.withSteps n) m' ∧ Step c s (s.withSteps n) [] m m' ∧
      SameOutside m.dmem m'.dmem (limW (c.env m ex ro ret) lim) := by
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs : SameOutside m.dmem m'.dmem (limW (c.env m ex ro ret) lim) :=
    hm.sameOutside_within hwf hw
  have hok' := h.frameFree_ok (ex := ex) (ret := ret) hok
  have hrs : rspOf m' = c.R := by
    have := hm.regs .rsp _ hrsp
    show m'.regs.get64 .rsp = c.R
    rw [this]
    exact (LoopEnv.env_ptr c.loopRegs_frame 8).trans (BitVec.sub_add_cancel _ _)
  refine ⟨h.agree hrs (hm.df.trans h.df) (hm.regs _ _ hr15) hk
      (fun p hp ↦ hs p fun hw ↦ hp (hok' p hw).1)
      (fun p hp ↦ hs p fun hw ↦ (hok' p hw).2 (hp.elim (.inr ∘ .inl) .inl)) hst,
    Step.of_writes h hk hs (fun p hp ↦ .inl (hok' p hp).1) rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      (.of_block fun p hp ↦ hs p fun hw ↦ h.held.blocks_off (LoopEnv.inRegions_mono (fun _ ↦ LS.hs_blocks) hp) (hok' p hw).1),
    hs⟩

/-- **A walk's leaf that wrote the frame**, off the step count too: the loop's state `s` again. -/
theorem On.leaf (h : On c s m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hr15 : S.reg .r15 = some (.reg .r15))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : frameFree true ro lim = true) :
    On c s m' ∧ Step c s s [] m m' ∧ SameOutside m.dmem m'.dmem (limW (c.env m ex ro ret) lim) := by
  have hs : SameOutside m.dmem m'.dmem (limW (c.env m ex ro ret) lim) :=
    hm.sameOutside_within hwf hw
  have hok' := h.frameFree_ok (ex := ex) (ret := ret) hok
  have hok0 : frameFree false ro lim = true := by
    simp only [frameFree, keepRanges, Bool.and_eq_true, List.all_eq_true, List.mem_append,
      Bool.or_eq_true, decide_eq_true_eq] at hok ⊢
    exact ⟨hok.1, fun q hq ↦ ⟨(hok.2 q hq).1, fun r hr ↦ (hok.2 q hq).2 r (hr.imp_right fun h ↦ by simp at h)⟩⟩
  exact h.leafS hwf hm hrsp hr15 hw hok0 (n := s.r.steps)
    (h.held.steps.of_agree fun i hi ↦ hs _ fun hw ↦ (hok' _ hw).2 (.inr (.inr ⟨rfl, inRange_off0 hi⟩)))

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
