module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Hints.Words
public import Elf.X64.Sym.Cfg.Frame

/-!
# `walk::<Mem>`'s handlers: from the loop's state to the symbolic executor and back (x86-64)

A handler's proof walks the code (`sym_walk`, `walk_then`) from its entry in the environment of the
machine there (`Ctx.env`), whose first five regions are the loop's fixed ones (`Ctx.fixedRegs`):

| region | what | bytes |
|---|---|---|
| `0` | the frame, from `R - 8` (a callee's return slot): a frame slot `o` is its byte `o + 8` | `2696` |
| `1` | the result | `walkResBytes` |
| `2` | the `Mem` | `memBytes` |
| `3` | the `Run` | `runBytes` |
| `4` | the `Vec<Lanes>`'s header | `24` |

then the handler's own (`ex`: a page's cells, the hint, the op, the plan's slices…). The walks'
symbolic state (`handlerS`) has RSP `.ptr 0 8` and knows the frame's pointers and constants
(`loopWords`), so a load of the `Mem`'s address from `8(%rsp)` lands in region 2.

- `On.env_wf`: the environment is well formed, given the extra regions' facts.
- `On.handler_match`: the machine at the entry matches `handlerS`, given the extra registers',
  words' and aliases' facts.
- `On.keepsLocals`: a handler whose walks write the frame only outside its locals (`localsFree`, a
  check on the leaves' write ranges) keeps them (`KeepsLocals`).
- `On.frame_of_same`: writes inside the loop's regions are a runtime `Frame` (`Step.frame`'s form).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)

@[expose] public section

/-! ## The environment and the symbolic state -/

/-- The frame's bytes from `R - 8`: a callee's return slot, the locals, the pushes and the entry's
return address. -/
abbrev frameBytes : Nat := walkFrame + 8

/-- **A handler's environment** at `m`: the loop's fixed regions, then `ex`; `ro` the read-only
regions, `ret` the return address of the walks' calls. -/
def Ctx.env [Kraken.Labels] (c : Ctx) (m : MachineData) (ex : List Region) (ro : List Nat)
    (ret : BitVec 64) : Env :=
  { Env.ofMachine m (c.fixedRegs ++ ex) (ret := ret) with roRegions := ro }

/-- **The frame's words a handler's walks know**, as `Write`s of region 0 (a slot `o` at `o + 8`):
the `Mem` (`8`), the result (`24`), the `Mem`'s g-power table, unwritten reads and `72` (`704`,
`1224`, `1360`), the `Run` (`984`) and its rows (`2096`), the `Vec<Lanes>` (`1424`), the profile's
`None` (`1384`), `2^60 - 1` (`2088`). -/
def loopWords : List Write :=
  [⟨0, 16, 8, .ptr 2 0⟩, ⟨0, 32, 8, .ptr 1 0⟩, ⟨0, 712, 8, .ptr 2 48⟩, ⟨0, 1232, 8, .ptr 2 24⟩,
    ⟨0, 1368, 8, .ptr 2 72⟩, ⟨0, 992, 8, .ptr 3 0⟩, ⟨0, 2104, 8, .ptr 3 48⟩,
    ⟨0, 1432, 8, .ptr 4 0⟩, ⟨0, 1392, 8, .lit (2 ^ 64 - 1)⟩, ⟨0, 2096, 8, .lit (2 ^ 60 - 1)⟩]

/-- The product's reduction constant `27` and the `0` above it (`128`, `136`, an `xmm` spill of the
iteration's, `IterLocals`), as region 0's words: a handler that multiplies adds them to its words
(`c27_words`). -/
def c27Words : List Write := [⟨0, 136, 8, .lit 27⟩, ⟨0, 144, 8, .lit 0⟩]

/-- The fixed regions' sizes. -/
def fixedSizes : List Nat := [frameBytes, walkResBytes, memBytes, runBytes, 24]

/-- **A handler's symbolic state at its entry**: the fixed regions, then `ex` (sizes); RSP
`.ptr 0 8` and the registers `regs`; the words `loopWords` and `ws`; the aliases `al`; `ro` the
read-only regions; the label regions `labs` (a label and the index of the region at it); the
bounds `bd` (an indexed load's index below its bound). -/
def handlerS (ex : List Nat) (ro : List Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (labs : List (Label × Nat) := [])
    (bd : List (Sym × Nat) := []) : SState :=
  { initRo ro (fixedSizes ++ ex) ((.rsp, .ptr 0 8) :: regs) labs bd al with
    known := loopWords ++ ws }

/-! ## The locals' bytes, by ranges of region 0 -/

/-- The locals' ranges `(offset, bytes)` in region 0 (`slotBytes`, `iterBytes`, and with `hl`
`hintLoopBytes`; a slot `o` at `o + 8`). -/
def localRanges (hl : Bool) : List (Nat × Nat) :=
  slotOffs.map (fun w ↦ (w.1 + 8, w.2)) ++
    [(1488, 4), (1364, 4), (1800, 8), (2120, 8), (2112, 8), (2640, 56)] ++
    [(28, 4), (88, 4), (440, 8), (1240, 8), (56, 8), (80, 8), (136, 8), (144, 8)] ++
    (if hl then [(456, 8), (1024, 8), (752, 8), (976, 8)] else [])

/-- **The leaves' writes miss the locals**: the frame is not read-only; each range of `lim` in
region 0 misses `localRanges`, and each other range lies in its region (of the sizes
`fixedSizes ++ exs`). -/
def localsFree (hl : Bool) (ro exs : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  !ro.contains 0 && lim.all fun q ↦
    if q.1 = 0 then (localRanges hl).all fun r ↦ decide (q.2.2 ≤ r.1) || decide (r.1 + r.2 ≤ q.2.1)
    else decide (q.2.2 ≤ ((fixedSizes ++ exs)[q.1]?).getD 0)

/-! ## Facts of `On` -/

theorem regionsOk_snd : ∀ l : List (BitVec 64 × Nat), RegionsOk (l.map (·.2)) l
  | [] => trivial
  | _ :: l => ⟨rfl, regionsOk_snd l⟩

theorem allOf_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, allOf_forall fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

omit [Host] in
theorem Ctx.fixedRegs_frame (c : Ctx) : c.fixedRegs[0]? = some (c.R - 8#64, frameBytes) := rfl

/-- The loop's regions are pairwise apart and do not wrap. -/
theorem On.disj (h : On c s L m) : Disjoint (s.regions c) := h.held.disj

theorem On.fixed_noWrap (h : On c s L m) {r : Region} (hr : r ∈ c.fixedRegs) : NoWrap r.1 r.2 :=
  h.disj.1 r (List.mem_append_left _ hr)

/-- Two of the fixed regions, at distinct indices, are apart. -/
theorem On.fixed_apart (h : On c s L m) {i j : Nat} {a b : Region} (hij : i ≠ j)
    (ha : c.fixedRegs[i]? = some a) (hb : c.fixedRegs[j]? = some b) : Apart a.1 a.2 b.1 b.2 := by
  have hp := h.disj.2
  unfold LS.regions at hp
  have hp' := List.Pairwise.sublist (List.sublist_append_left c.fixedRegs s.blocks) hp
  rw [List.pairwise_iff_getElem] at hp'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact hp' i j hi hj hlt
  · exact (hp' j i hj hi hlt).symm

/-- The frame's bytes do not wrap around. -/
theorem On.frame_noWrap (h : On c s L m) : NoWrap (c.R - 8#64) frameBytes :=
  h.fixed_noWrap (r := c.frameReg) (by simp [Ctx.fixedRegs])

/-- **The environment at a machine `y` with the fixed regions mapped is well formed**, given the
extra regions: data memory not wrapping around, apart from the fixed regions, and apart from each
other unless both are read-only (indices `5 + j`). -/
theorem On.env_wf_mapped (h : On c s L m) {y : MachineData}
    (hmap : ∀ r ∈ c.fixedRegs, Mapped y.dmem r.1 r.2) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64}
    (hex : ∀ e ∈ ex, Mapped y.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hfix : ∀ e ∈ ex, ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2)
    (hpair : ∀ j j' e e', j ≠ j' → (5 + j ∉ ro ∨ 5 + j' ∉ ro) → ex[j]? = some e →
      ex[j']? = some e' → Apart e.1 e.2 e'.1 e'.2) :
    (c.env y ex ro ret).WFRo := by
  have hlen : c.fixedRegs.length = 5 := rfl
  refine Env.wf_of_ro (allOf_forall fun e he ↦ ?_) fun r r' b b' n n' hro hne hb hb' ↦ ?_
  · change e ∈ c.fixedRegs ++ ex at he
    rcases List.mem_append.mp he with he | he
    · exact ⟨hmap e he, h.fixed_noWrap he⟩
    · exact hex e he
  · change (c.fixedRegs ++ ex)[r]? = some (b, n) at hb
    change (c.fixedRegs ++ ex)[r']? = some (b', n') at hb'
    by_cases hr : r < 5 <;> by_cases hr' : r' < 5
    · rw [List.getElem?_append_left (by omega)] at hb hb'
      exact h.fixed_apart hne hb hb'
    · rw [List.getElem?_append_left (by omega)] at hb
      rw [List.getElem?_append_right (by omega)] at hb'
      exact (hfix _ (List.mem_of_getElem? hb') _ (List.mem_of_getElem? hb)).symm
    · rw [List.getElem?_append_right (by omega)] at hb
      rw [List.getElem?_append_left (by omega)] at hb'
      exact hfix _ (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hb')
    · rw [List.getElem?_append_right (by omega)] at hb hb'
      rw [hlen] at hb hb'
      exact hpair (r - 5) (r' - 5) _ _ (by omega)
        (.inl (by rw [show 5 + (r - 5) = r by omega]; exact hro)) hb hb'

/-- **The environment at the loop's machine is well formed** (`On.env_wf_mapped`). -/
theorem On.env_wf (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hex : ∀ e ∈ ex, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hfix : ∀ e ∈ ex, ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2)
    (hpair : ∀ j j' e e', j ≠ j' → (5 + j ∉ ro ∨ 5 + j' ∉ ro) → ex[j]? = some e →
      ex[j']? = some e' → Apart e.1 e.2 e'.1 e'.2) :
    (c.env m ex ro ret).WFRo :=
  h.env_wf_mapped h.held.mapped hex hfix hpair

omit [Host] in
/-- The fixed regions' bases. -/
theorem Ctx.env_base_fixed [Kraken.Labels] (c : Ctx) (m : MachineData) (ex : List Region)
    (ro : List Nat) (ret : BitVec 64) {j : Nat} {r : Region} (hj : c.fixedRegs[j]? = some r) :
    (c.env m ex ro ret).regions[j]? = some r := by
  change (c.fixedRegs ++ ex)[j]? = some r
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, hj]

omit [Host] in
/-- A frame slot's byte, as region 0's. -/
theorem Ctx.slot_add (c : Ctx) (o i : Nat) :
    c.slot o + BitVec.ofNat 64 i = c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i) := by
  unfold Ctx.slot
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  abel

omit [Host] in
/-- A slot's word, as bytes of region 0. -/
theorem slot_byte {d : DataMem} {o v : Nat} (h : WordAt d (c.slot o) 8 v) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < 8) :
    d.get? (c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i) := by
  rw [← c.slot_add, Hints.get?_of_wordAt h hi, Hints.byteOf_eq', hx]

/-- The slot's words of `On`. -/
theorem On.slot (h : On c s L m) {w : Nat × Nat × Nat} (hw : w ∈ slotWords c s L) :
    WordAt m.dmem (c.slot w.1) w.2.1 w.2.2 :=
  h.slots.1 w hw

/-- **The machine at a handler's entry matches `handlerS`**, given the extra regions' sizes, the
extra registers, words and aliases. -/
theorem On.handler_match [Kraken.Labels] (h : On c s L m)
    {ex : List Region} {ro : List Nat} {ret : BitVec 64}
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
  have hb : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r → (c.env m ex ro ret).base j = r.1 :=
    fun hj ↦ Env.base_eq (c.env_base_fixed m ex ro ret hj)
  have hp : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r → ∀ n : Nat,
      (Sym.ptr j (n : Int)).eval (c.env m ex ro ret) = r.1 + BitVec.ofNat 64 n :=
    fun hj n ↦ eval_ptr (c.env_base_fixed m ex ro ret hj) n
  have hregs' : AllOf (fun p : Reg64 × Sym ↦ m.regs.get64 p.1 = p.2.eval (c.env m ex ro ret))
      ((.rsp, .ptr 0 8) :: regs) := by
    refine ⟨?_, allOf_forall hregs⟩
    show rspOf m = Sym.eval _ (Sym.ptr 0 ((8 : Nat) : Int))
    rw [hp c.fixedRegs_frame 8, h.rsp]
    exact (BitVec.sub_add_cancel _ _).symm
  refine { match_ofMachine_ro (ro := ro) (sregions := fixedSizes ++ ex.map (·.2)) (labels := labs)
      (bounds := bd) ?_ hregs' (allOf_forall hlabs) (allOf_forall hbd) (allOf_forall hal) with known := ?_ }
  · show RegionsOk ((c.fixedRegs ++ ex).map (·.2)) (c.fixedRegs ++ ex)
    exact regionsOk_snd _
  · intro w hw i hi
    rcases List.mem_append.mp hw with hw | hw
    · have hs : ∀ {o v : Nat} {x : BitVec 64}, (o, 8, v) ∈ slotWords c s L → x.toNat = v →
          ∀ i < 8, m.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i) :=
        fun hw hx i hi ↦ slot_byte (h.slot hw) hx hi
      have hw0 : (c.env m ex ro ret).base 0 = c.R - 8#64 := hb c.fixedRegs_frame
      have hv : ∀ {j : Nat} {r : Region} (o : Int), c.fixedRegs[j]? = some r →
          ((Sym.ptr j o).eval (c.env m ex ro ret)).toNat = (r.1 + BitVec.ofInt 64 o).toNat :=
        fun o hj ↦ by
          show ((c.env m ex ro ret).base _ + BitVec.ofInt 64 o).toNat = _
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

omit [Host] in
/-- **The reduction constant's words**, from the iteration's locals, as `On.handler_match`'s `hws`
takes them. -/
theorem c27_words [Kraken.Labels] {pc steps fp : Nat} {d : DataMem} (hit : IterLocals c pc steps fp d)
    {env : Env} (h0 : env.base 0 = c.R - 8#64) :
    ∀ w ∈ c27Words, ∀ i < w.n, d.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [c27Words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> simp only at hi ⊢ <;> rw [h0]
  · exact slot_byte hit.2.2.2.2.2.2.1 (by rw [Sym.eval, BitVec.toNat_ofNat]) hi
  · exact slot_byte hit.2.2.2.2.2.2.2 (by rw [Sym.eval, BitVec.toNat_ofNat]) hi

/-! ## Leaving a handler -/

omit [Host] in
/-- A local's byte is in the frame, at an offset in a range of `localRanges`. -/
theorem local_range {hl : Bool} (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64}
    (hp : slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) :
    ∃ r ∈ localRanges hl, (c.R - 8#64).toNat + r.1 ≤ p.toNat ∧
      p.toNat < (c.R - 8#64).toNat + r.1 + r.2 := by
  have hin : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → 0 < n → InRange (c.slot o) n p →
      (c.R - 8#64).toNat + (o + 8) ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (o + 8) + n := by
    intro o n hle hn h
    have ha : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by
      simpa using c.slot_add o 0
    have hF : frameBytes = 2696 := rfl
    unfold NoWrap at hnw
    rw [hF] at hnw hle
    have hta : (c.slot o).toNat = (c.R - 8#64).toNat + (o + 8) := by
      rw [ha, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o + 8) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [inRange_iff (by rw [hta]; omega), hta] at h
    exact h
  have hle : ∀ w ∈ slotOffs ++ pcOffs, w.1 + 8 + w.2 ≤ frameBytes ∧ 0 < w.2 := by decide
  rcases hp with ((⟨w, hw, h⟩ | h | h | h | h | h | h) | (h | h | h | h | h | h | h | h) |
    ⟨hl', h | h | h | h⟩)
  · have hw' := c.slotOffs_sub hw
    refine ⟨(w.1 + 8, w.2), ?_, hin (hle w hw').1 (hle w hw').2 h⟩
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem hw')))
    · simp only [pcOffs, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [localRanges]
  all_goals
    try subst hl'
    refine ⟨(_, _), ?_, hin (by decide) (by decide) h⟩
    simp [localRanges]

omit [Host] in
/-- The locals' ranges lie in the frame. -/
theorem localRanges_le (hl : Bool) : ∀ r ∈ localRanges hl, r.1 + r.2 ≤ frameBytes := by
  cases hl <;> decide

/-- **A handler keeps the locals** when the machine's memory changed only in its walks' write
ranges `lim`, which miss them (`localsFree`), and in `X`, off the frame. -/
theorem On.keepsLocals [Kraken.Labels] (h : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {hl : Bool} {lim : List (Nat × Nat × Nat)}
    (hok : localsFree hl ro (ex.map (·.2)) lim = true) {X : BitVec 64 → Prop} {m' : MachineData}
    (hs : SameOutside m.dmem m'.dmem fun a ↦ (∃ q ∈ lim, ∃ b sz,
      (c.env m ex ro ret).regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ a.toNat ∧
        a.toNat < b.toNat + q.2.2) ∨ X a)
    (hX : ∀ a, X a → ¬ InRange (c.R - 8#64) frameBytes a) : KeepsLocals c hl m m' := by
  intro p hp
  have hnw := h.frame_noWrap
  obtain ⟨r, hr, h1, h2⟩ := local_range hnw hp
  have hrle := localRanges_le hl r hr
  have hpf : InRange (c.R - 8#64) frameBytes p := by
    unfold NoWrap at hnw
    rw [inRange_iff hnw]
    omega
  refine hs p ?_
  rintro (⟨q, hq, b, sz, hb, hq1, hq2⟩ | hx)
  · simp only [localsFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
      List.any_eq_false, beq_iff_eq, List.all_eq_true] at hok
    obtain ⟨hro0, hall⟩ := hok
    have hq' := hall q hq
    by_cases hq0 : q.1 = 0
    · simp only [hq0, ↓reduceIte] at hq'
      have hb0 : (c.env m ex ro ret).regions[q.1]? = some (c.R - 8#64, frameBytes) := by
        rw [hq0]; rfl
      rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := List.all_eq_true.mp hq' r hr
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      omega
    · simp only [hq0, ↓reduceIte, decide_eq_true_eq] at hq'
      have hsz : sz = ((fixedSizes ++ ex.map (·.2))[q.1]?).getD 0 := by
        have : (c.fixedRegs ++ ex)[q.1]? = some (b, sz) := hb
        have hm := congrArg (Option.map (·.2)) this
        rw [← List.getElem?_map] at hm
        show sz = (((c.fixedRegs ++ ex).map (·.2))[q.1]?).getD 0
        rw [hm]; rfl
      have hap := hwf.disjointOf 0 q.1 (c.R - 8#64) b frameBytes sz
        (fun h0 ↦ hro0 0 h0 rfl) (Ne.symm hq0) rfl hb
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hpf
      omega
  · exact hX p hx hpf

/-- **Writes inside the loop's regions are a runtime frame**: the runtime's state kept, the fixed
regions written, the blocks given. -/
theorem On.frame_of_same (h : On c s L m) {m' : MachineData} (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRegions (s.regions c))) :
    KeccakGkr.Frame c.rt s.σ s.σ (InRegions c.fixedRegs) (InRegions s.blocks) m m' := by
  obtain ⟨-, hinv, hla, -, hgot, -⟩ := h.rt
  have hsplit : ∀ p, InRegions (s.regions c) p → InRegions c.fixedRegs p ∨ InRegions s.blocks p :=
    fun p ⟨r, hr, hp⟩ ↦ (List.mem_append.mp hr).imp (fun hr ↦ ⟨r, hr, hp⟩) fun hr ↦ ⟨r, hr, hp⟩
  refine ⟨fun p _ ↦ hk p, c.rt.inv_frame _ _ _ hinv fun p hp ↦ hs p fun hin ↦ h.held.notOwned p hin hp,
    ⟨hla.1, hla.2.1, fun b hb ↦ ?_⟩, fun p hp ↦ hs p fun hin ↦ hp (.inr ?_), fun p hp ↦ .inl hp,
    ⟨fun l hl ↦ ⟨(hgot.1 l hl).1.of_agree fun i hi ↦ hs _ fun ⟨r, hr, hp⟩ ↦
      h.held.got r hr l hl i hi hp, (hgot.1 l hl).2⟩, hgot.2⟩, rfl, rfl⟩
  · obtain ⟨hm, hnw, h0, hlt⟩ := hla.2.2 b hb
    exact ⟨fun i hi ↦ hk _ (hm i hi), hnw, h0, hlt⟩
  · rcases hsplit p hin with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)

end

end

/-! ## The objects where memory agrees -/

@[expose] public section
open ProverX64V3Clmul.Hints (inRange_off inRange_off0 inRange_sub WordAt.of_agreeIn VecHdrAt.of_agree
  GPowAt.of_agree)
open ProverX64V3Clmul.Execute.SegRun (CellAt PagesAt LinksAt MemAt TableHdrAt StreamAt cellAddr
  linkBucket pageCells cellBytes)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (RawTable)
open ProverAsm.Model.Hints (GPow)

variable {d d' : DataMem}

/-- A word at the start of a range where memory agrees. -/
theorem wordAt_of_agree0 {a : BitVec 64} {N n v : Nat} (h : WordAt d a n v) (hn : n ≤ N)
    (hag : ∀ p, InRange a N p → d'.get? p = d.get? p) : WordAt d' a n v :=
  h.of_agree fun i hi ↦ hag _ (inRange_off0 (by omega))

/-- A `Vec`'s block holds its element `i < cap`'s bytes. -/
theorem VecHdr.inBlock {h : VecHdr} {size i j : Nat} (hi : i < h.cap.toNat) (hj : j < size) :
    InRegions (h.block size) (h.ptr + BitVec.ofNat 64 (size * i) + BitVec.ofNat 64 j) := by
  have hc : h.cap ≠ 0 := fun h0 ↦ by simp [h0] at hi
  refine ⟨(h.ptr, size * h.cap.toNat), by simp only [VecHdr.block, hc, ite_false, List.mem_singleton],
    inRange_off ?_⟩
  have : size * (i + 1) ≤ size * h.cap.toNat := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  omega

/-- **A cell stays** where memory agrees on its 32 bytes. -/
theorem cellAt_of_agree {a : BitVec 64} {x : Cell} (h : CellAt d a x)
    (hag : ∀ p, InRange a cellBytes p → d'.get? p = d.get? p) : CellAt d' a x :=
  ⟨wordAt_of_agree0 h.c0 (by decide) hag, WordAt.of_agreeIn (o := 8) h.c1 (by decide) hag,
    WordAt.of_agreeIn (o := 16) h.c2 (by decide) hag, WordAt.of_agreeIn (o := 24) h.count
      (by decide) hag, WordAt.of_agreeIn (o := 28) h.state (by decide) hag⟩


theorem inRange_mono {a p : BitVec 64} {n N : Nat} (h : n ≤ N) (hp : InRange a n p) :
    InRange a N p := Nat.lt_of_lt_of_le hp h

theorem inRegions_mono {l l' : List Region} (h : ∀ r ∈ l, r ∈ l') {p : BitVec 64}
    (hp : InRegions l p) : InRegions l' p :=
  let ⟨r, hr, hp⟩ := hp; ⟨r, h r hr, hp⟩

/-- Two words at one place are one. -/
theorem wordAt_unique {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v) (h' : WordAt d a n v') :
    v = v' := h.2.symm.trans h'.2

/-- **A page table stays** where memory agrees on its header, its block and its pages. -/
theorem pagesAt_of_agree {a : BitVec 64} {h : VecHdr} {pg : Nat → BitVec 64} {n : Nat}
    {cells : Nat → Cell} (H : PagesAt d a h pg n cells)
    (hag : ∀ p, InRange a 24 p ∨ InRegions (h.block 8) p ∨ InRegions (pageRegs pg n) p →
      d'.get? p = d.get? p) : PagesAt d' a h pg n cells := by
  have hA : ∀ p, InRange a 24 p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inl hp)
  refine ⟨⟨wordAt_of_agree0 H.hdr.1 (by decide) hA, WordAt.of_agreeIn (o := 8) H.hdr.2 (by decide) hA⟩,
    WordAt.of_agreeIn (o := 16) H.len (by decide) hA, H.le, fun i hi ↦ ?_, fun x hx ↦ ?_⟩
  · have hle := H.le
    exact (H.ptr i hi).of_agree fun j hj ↦ hag _ (.inr (.inl (VecHdr.inBlock (by omega) hj)))
  · refine cellAt_of_agree (H.cell x hx) fun p hp ↦ hag p (.inr (.inr ⟨(pg (x / pageCells), pageBytes),
      ?_, inRange_sub ?_ hp⟩))
    · simp only [pageRegs, List.mem_map, List.mem_range]
      exact ⟨x / pageCells, Nat.div_lt_of_lt_mul hx, rfl⟩
    · have := Nat.mod_lt x (show 0 < pageCells by decide)
      simp only [pageBytes, cellBytes, pageCells] at this ⊢
      omega

/-- **The links stay** where memory agrees on the table's header (32 bytes), its control bytes,
its full buckets and the full buckets' `Vec`s' blocks (`lv`, as `MemFullAt.linkVecs` has them). -/
theorem linksAt_of_agree {a ctrl : BitVec 64} {t : RawTable (List Nat)} {links : Nat → List Nat}
    {lv : List Region} (H : LinksAt d a ctrl t links)
    (hlv : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 → ∃ v : VecHdr,
      VecHdrAt d (linkBucket ctrl i + 8#64) v (t.val i).length ∧ ∀ b ∈ v.block 4, b ∈ lv)
    (hag : ∀ p, InRange a 32 p ∨ InRange ctrl (t.mask + 16) p ∨
      (∃ i ≤ t.mask, (t.ctrl i).toNat < 0x80 ∧ InRange (linkBucket ctrl i) 32 p) ∨
      InRegions lv p → d'.get? p = d.get? p) : LinksAt d' a ctrl t links := by
  have hA : ∀ p, InRange a 32 p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inl hp)
  refine ⟨⟨wordAt_of_agree0 H.hdr.ptr (by decide) hA, WordAt.of_agreeIn (o := 8) H.hdr.mask
    (by decide) hA, WordAt.of_agreeIn (o := 24) H.hdr.items (by decide) hA, fun j hj ↦ ?_⟩,
    fun i hi hf ↦ ?_, H.rep, H.nonempty⟩
  · rw [hag _ (.inr (.inl (inRange_off0 hj)))]
    exact H.hdr.ctrlBytes j hj
  · obtain ⟨hk, hv, hvh, hcont⟩ := H.full i hi hf
    have hB : ∀ p, InRange (linkBucket ctrl i) 32 p → d'.get? p = d.get? p :=
      fun p hp ↦ hag p (.inr (.inr (.inl ⟨i, hi, hf, hp⟩)))
    obtain ⟨v, hv', hb⟩ := hlv i hi hf
    have hp : hv.ptr = v.ptr := BitVec.eq_of_toNat_eq (wordAt_unique hvh.2.1 hv'.2.1)
    have hc : hv.cap = v.cap := BitVec.eq_of_toNat_eq (wordAt_unique hvh.1 hv'.1)
    refine ⟨wordAt_of_agree0 hk (by decide) hB, hv, VecHdrAt.of_agree hvh fun p hp ↦
      hB p (inRange_sub (o := 8) (by decide) hp), fun j hj ↦ (hcont j hj).of_agree fun k hk ↦ ?_⟩
    have hle := hvh.2.2.2
    rw [hp]
    exact hag _ (.inr (.inr (.inr (inRegions_mono hb (VecHdr.inBlock (by rw [← hc]; omega) hk)))))

/-- **A hashbrown table stays** where memory agrees on its header (32 bytes), its control bytes
and its full buckets (`size` bytes each, holding entries of at most `size` bytes). -/
theorem rawTableAt_of_agree {K V : Type} {size : Nat} {enc : K → V → List UInt8} {a ctrl : BitVec 64}
    {t : HashTable.RawTable K V} (H : HashTable.RawTableAt size enc d a ctrl t)
    (hlen : ∀ k v, (enc k v).length ≤ size)
    (hA : ∀ p, InRange a 32 p → d'.get? p = d.get? p)
    (hC : ∀ p, InRange ctrl (t.mask + 16) p → d'.get? p = d.get? p)
    (hB : ∀ p, (∃ i ≤ t.mask, (t.ctrl i).toNat < 0x80 ∧ InRange (HashTable.bucketAt ctrl size i) size p) →
      d'.get? p = d.get? p) : HashTable.RawTableAt size enc d' a ctrl t :=
  ⟨wordAt_of_agree0 H.ptr (by decide) hA, WordAt.of_agreeIn (o := 8) H.mask (by decide) hA,
    WordAt.of_agreeIn (o := 16) H.growth (by decide) hA, WordAt.of_agreeIn (o := 24) H.items
      (by decide) hA, H.align, fun j hj ↦ by
      rw [hC _ (inRange_off0 hj)]; exact H.ctrlBytes j hj,
    fun i hi hf ↦ ProverX64V3Clmul.Hints.BytesAt.of_agree (H.elems i hi hf) fun j hj ↦
      hB _ ⟨i, hi, hf, inRange_off0 (Nat.lt_of_lt_of_le hj (hlen _ _))⟩⟩

/-- **The links' generic table stays** where memory agrees on its header, control bytes and full
buckets. -/
theorem genTableAt_of_agree {a ctrl : BitVec 64} {t : RawTable (List Nat)}
    (H : SegWalk.GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d a ctrl t)
    (hA : ∀ p, InRange a 32 p → d'.get? p = d.get? p)
    (hC : ∀ p, InRange ctrl (t.mask + 16) p → d'.get? p = d.get? p)
    (hB : ∀ p, (∃ i ≤ t.mask, (t.ctrl i).toNat < 0x80 ∧ InRange (linkBucket ctrl i) 32 p) →
      d'.get? p = d.get? p) :
    SegWalk.GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d' a ctrl t := by
  obtain ⟨g, hg, hm, hi, hc, hk, hrep⟩ := H
  refine ⟨g, rawTableAt_of_agree hg (fun k v ↦ by simp [HashTable.enc32, HashTable.u32Bytes])
    hA (fun p hp ↦ hC p (by rwa [← hm])) (fun p ⟨i, hi', hf, hp⟩ ↦ hB p ⟨i, hm ▸ hi',
      by rwa [← hc i], hp⟩), hm, hi, hc, hk, hrep⟩

/-- The `Mem`'s bytes `MemFullAt` reads: all but the hint name (`744`, 16 bytes) and the conflict's
pc (`764`). -/
def MemRead (a p : BitVec 64) : Prop := InRange a 744 p ∨ InRange (a + 760#64) 4 p

/-- **The `Mem`'s bytes `Held` reads**: `MemFullAt`'s, and in a pass the conflict's pc (`764`). -/
def _root_.ProverX64V3Clmul.Execute.WalkMem.Ctx.MemReads (c : Ctx) (p : BitVec 64) : Prop :=
  MemRead c.ma p ∨ (c.pc.isSome ∧ InRange (c.ma + 764#64) 4 p)

/-- **The `Mem` stays** where memory agrees on its 768 bytes, its blocks, its links' control
bytes and full buckets. -/
theorem memFullAt_of_agree {a : BitVec 64} {hm : MemHdrs} {x : ProverAsm.Model.Execute.Mem GPow}
    (H : MemFullAt d a hm x)
    (hag : ∀ p, MemRead a p ∨ InRegions (hm.blocks x) p ∨
      InRange hm.ctrl (hm.t.mask + 16) p ∨
      (∃ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 ∧ InRange (linkBucket hm.ctrl i) 32 p) →
      d'.get? p = d.get? p) : MemFullAt d' a hm x := by
  have hA : ∀ p, InRange a 744 p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inl (.inl hp))
  have hBl : ∀ {l : List Region}, (∀ r ∈ l, r ∈ hm.blocks x) → ∀ p, InRegions l p →
      d'.get? p = d.get? p := fun hl p hp ↦ hag p (.inr (.inl (inRegions_mono hl hp)))
  have hsub : ∀ {o N : Nat} {p : BitVec 64}, o + N ≤ 744 → InRange (a + BitVec.ofNat 64 o) N p →
      d'.get? p = d.get? p := fun hN hp ↦ hA _ (inRange_sub hN hp)
  obtain ⟨⟨hpages, hlinks, hused, hle, hcounts⟩, hg, hinv, ⟨hrd, hrds⟩, hfresh, hlinksLt, hgen,
    hpt, ⟨lvh, hlvh, hlv⟩, hform⟩ := H
  have hlv' : ∀ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 → ∃ v : VecHdr,
      VecHdrAt d (linkBucket hm.ctrl i + 8#64) v (hm.t.val i).length ∧ ∀ b ∈ v.block 4, b ∈ hm.lv :=
    fun i hi hf ↦ ⟨lvh i, (hlv i hi hf).1, fun b hb ↦ by
      rw [hlvh]
      have him : i ∈ (List.range (hm.t.mask + 1)).filter
          fun i ↦ decide ((hm.t.ctrl i).toNat < 0x80) := by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨by omega, hf⟩
      exact List.mem_flatMap.mpr ⟨i, him, hb⟩⟩
  have hbk : ∀ p, (∃ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 ∧
      InRange (linkBucket hm.ctrl i) 32 p) → d'.get? p = d.get? p :=
    fun p hp ↦ hag p (.inr (.inr (.inr hp)))
  refine ⟨⟨pagesAt_of_agree hpages fun p hp ↦ ?_, linksAt_of_agree hlinks hlv' fun p hp ↦ ?_,
    WordAt.of_agreeIn (o := 736) hused (by decide) hA, hle,
    wordAt_of_agree0 hcounts (le_refl _) fun p hp ↦ hag p (.inl (.inr hp))⟩, hg.of_agree fun p hp ↦ ?_, hinv,
    ⟨VecHdrAt.of_agree hrd fun p hp ↦ hsub (o := 24) (by decide) hp,
      fun i hi ↦ (hrds i hi).of_agree fun j hj ↦ ?_⟩, hfresh, hlinksLt,
    genTableAt_of_agree hgen (fun p hp ↦ hsub (o := 696) (by decide) hp)
      (fun p hp ↦ hag p (.inr (.inr (.inl hp)))) hbk, hpt,
    ⟨lvh, hlvh, fun i hi hf ↦ ⟨VecHdrAt.of_agree (hlv i hi hf).1 fun p hp ↦ hbk p ⟨i, hi, hf,
      inRange_sub (o := 8) (by decide) hp⟩, (hlv i hi hf).2⟩⟩, hform⟩
  · rcases hp with hp | hp | hp
    · exact hA p (inRange_mono (by decide) hp)
    · exact hBl (fun r hr ↦ by simp [MemHdrs.blocks, hr]) p hp
    · exact hBl (fun r hr ↦ by simp [MemHdrs.blocks, hr]) p hp
  · rcases hp with hp | hp | hp | hp
    · exact hsub (o := 696) (by decide) hp
    · exact hag p (.inr (.inr (.inl hp)))
    · exact hag p (.inr (.inr (.inr hp)))
    · exact hBl (fun r hr ↦ by simp [MemHdrs.blocks, hr]) p hp
  · rcases hp with hp | hp
    · exact hsub (o := 48) (by decide) hp
    · exact hBl (fun r hr ↦ by simp [MemHdrs.blocks, hr]) p hp
  · have hle := hrd.2.2.2
    exact hBl (fun r hr ↦ by simp [MemHdrs.blocks, hr]) _ (VecHdr.inBlock (by omega) hj)


/-- A word inside a read-only region of the walk where memory agrees on them. -/
theorem roWord_of_agree [Kraken.Labels] {q : Region} (hq : q ∈ roData) {o n v : Nat} (hon : o + n ≤ q.2)
    (h : WordAt d (q.1 + BitVec.ofNat 64 o) n v)
    (hag : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p) :
    WordAt d' (q.1 + BitVec.ofNat 64 o) n v :=
  WordAt.of_agreeIn h hon fun p hp ↦ hag p ⟨q, hq, hp⟩

/-- **The strings `ExecError::new` reads stay** where memory agrees on their bytes. -/
theorem errBytesAt_of_agree [Kraken.Labels] (h : ErrBytesAt d)
    (hag : ∀ p, InRegions errConstRegions p → d'.get? p = d.get? p) : ErrBytesAt d' :=
  fun pr hpr ↦ ProverX64V3Clmul.Hints.BytesAt.of_agree (h pr hpr) fun _ hi ↦
    hag _ ⟨_, List.mem_map_of_mem hpr, inRange_off0 hi⟩

/-- The strings `ExecError::new` reads are data memory. -/
theorem errBytesAt_mapped [Kraken.Labels] (h : ErrBytesAt d) {r : Region}
    (hr : r ∈ errConstRegions) : Mapped d r.1 r.2 := by
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hr
  intro i hi
  show (d.get? (addrOf pr.1 + BitVec.ofNat 64 i)).isSome
  rw [h pr hpr i hi]; rfl

/-- The strings `ExecError::new` reads are not empty. -/
theorem errConstRegions_pos [Kraken.Labels] : ∀ r ∈ errConstRegions, 0 < r.2 :=
  errConstRegion_pos

/-- **The jump tables stay** where memory agrees on the read-only data. -/
theorem jtAt_of_agree [Host] {k : Nat} (h : JtAt d k)
    (hag : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p) : JtAt d' k := by
  intro t ht
  obtain ⟨hm, hnw, hw⟩ := h t ht
  have hq : (addrOf (jtLabel t), 4 * jtSize t) ∈ roData := by
    simp only [roData, List.mem_append, List.mem_map, List.mem_range]
    exact .inl (.inl ⟨t, ht, rfl⟩)
  refine ⟨fun i hi ↦ by rw [hag _ ⟨_, hq, inRange_off0 hi⟩]; exact hm i hi, hnw, fun j hj ↦ ?_⟩
  obtain ⟨v, hv, he⟩ := hw j hj
  exact ⟨v, roWord_of_agree hq (o := 4 * j) (by simp only; omega) hv hag, he⟩

/-- **The walk's constants stay** where memory agrees on the read-only data. -/
theorem walkConsts_of_agree [Kraken.Labels] (h : WalkConsts d)
    (hag : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p) : WalkConsts d' := by
  obtain ⟨h1, a1, h0, a0, hk, hp⟩ := h
  have hb : ∀ {l : Label} {bs : List UInt8}, (addrOf l, 16) ∈ roData → bs.length = 16 →
      BytesAt d (addrOf l) bs → BytesAt d' (addrOf l) bs := fun hq hl hb ↦
    ProverX64V3Clmul.Hints.BytesAt.of_agree hb fun i hi ↦ hag _ ⟨_, hq, inRange_off0 (by omega)⟩
  refine ⟨hb (by simp [roData]) rfl h1, a1, hb (by simp [roData]) rfl h0, a0,
    keccakConsts_of_agree hk fun o ho i hi ↦ hag _ ⟨(addrOf o.1, o.2), ?_, inRange_off0 hi⟩,
    fun p hpm ↦ ⟨?_, (hp p hpm).2⟩⟩
  · simp only [roData, List.mem_append, List.mem_map]
    exact .inr ⟨_, ho, rfl⟩
  · have hpb := (hp p hpm).1
    simp only [memLinkPools, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl
    · exact hb (l := memLinkPoolLabel) (by simp [roData]) rfl hpb
    · exact hb (l := ProverAsm.Runtime.HashTable.linksPoolLabel) (by simp [roData]) rfl hpb


/-- A byte of element `i < cap` of a `Vec`'s elements is in its block. -/
theorem VecHdr.inBlock_of {h : VecHdr} {size i : Nat} (hi : i < h.cap.toNat) {p : BitVec 64}
    (hp : InRange (h.ptr + BitVec.ofNat 64 (size * i)) size p) : InRegions (h.block size) p := by
  have hc : h.cap ≠ 0 := fun h0 ↦ by simp [h0] at hi
  refine ⟨(h.ptr, size * h.cap.toNat), by simp only [VecHdr.block, hc, ite_false,
    List.mem_singleton], inRange_sub ?_ hp⟩
  have : size * (i + 1) ≤ size * h.cap.toNat := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  exact this

/-- **A stream stays** where memory agrees on its 40 bytes. -/
theorem streamAt_of_agree {a : BitVec 64} {e : BitVec 64 × Nat} {st : ProverAsm.Model.Execute.Stream}
    (h : StreamAt d a e st) (hag : ∀ p, InRange a 40 p → d'.get? p = d.get? p) : StreamAt d' a e st :=
  ⟨WordAt.of_agreeIn (o := 16) h.entries (by decide) hag,
    WordAt.of_agreeIn (o := 24) h.len (by decide) hag, h.present, h.size,
    WordAt.of_agreeIn (o := 32) h.next (by decide) hag⟩

/-- **A `Rows<_>` stays** where memory agrees on its 32 bytes and its chunks' `Vec`'s block. -/
theorem rowsAt_of_agree {a : BitVec 64} {h : RowsHdr} {n : Nat} (H : RowsAt d a h n)
    (hag : ∀ p, InRange a 32 p ∨ InRegions (h.outer.block 24) p → d'.get? p = d.get? p) :
    RowsAt d' a h n := by
  obtain ⟨ho, hn, hl, hc⟩ := H
  have hA : ∀ p, InRange a 32 p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inl hp)
  refine ⟨VecHdrAt.of_agree ho fun p hp ↦ hA p (inRange_mono (by decide) hp),
    WordAt.of_agreeIn (o := 24) hn (by decide) hA, hl, fun i hi ↦ ⟨(hc i hi).1,
      VecHdrAt.of_agree (hc i hi).2 fun p hp ↦ hag p (.inr (VecHdr.inBlock_of ?_ hp))⟩⟩
  have := ho.2.2.2
  omega

/-- **A `RowSet` stays** where memory agrees on its 192 bytes and its blocks. -/
theorem rowSetAt_of_agree {a : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh)
    (hag : ∀ p, InRange a 192 p ∨ InRegions (rowSetBlocks rh) p → d'.get? p = d.get? p) :
    RowSetAt d' a rh := by
  obtain ⟨hlen, hr⟩ := H
  refine ⟨hlen, fun j hj ↦ ?_⟩
  obtain ⟨n, hn⟩ := hr j hj
  refine ⟨n, rowsAt_of_agree hn fun p hp ↦ hag p ?_⟩
  rcases hp with hp | hp
  · exact .inl (inRange_sub (o := 32 * j) (by omega) hp)
  · refine .inr (inRegions_mono (fun r hr ↦ ?_) hp)
    have hz : j < (rh.zip rowBytes).length := by simp [hlen, rowBytes]; omega
    have hm := List.getElem_mem hz
    rw [List.getElem_zip] at hm
    exact List.mem_flatMap.mpr ⟨_, hm, List.mem_append_left _ hr⟩

/-- **The run's placeholders stay** where memory agrees on the `Run`'s bytes. -/
theorem runTaken_of_agree {ra : BitVec 64} (h : RunTaken d ra)
    (hag : ∀ p, InRange ra runBytes p → d'.get? p = d.get? p) : RunTaken d' ra := by
  obtain ⟨h0, h24, hrs, hw, h240⟩ := h
  have hrb : runBytes = 288 := rfl
  refine ⟨VecHdrAt.of_agree h0 fun p hp ↦ hag p (inRange_mono (by decide) hp),
    VecHdrAt.of_agree h24 fun p hp ↦ hag p (inRange_sub (o := 24) (by decide) hp),
    rowSetAt_of_agree hrs fun p hp ↦ ?_, fun j hj ↦ WordAt.of_agreeIn (hw j hj) (by omega) hag,
    WordAt.of_agreeIn (o := 240) h240 (by decide) hag⟩
  rcases hp with hp | hp
  · exact hag p (inRange_sub (o := 48) (by decide) hp)
  · have he : rowSetBlocks (List.replicate 6 (⟨⟨0, 8⟩, []⟩ : RowsHdr)) = [] := by decide
    rw [he] at hp
    obtain ⟨_, hr, _⟩ := hp
    cases hr


section
variable [Host] {c : Ctx} {s : LS}

/-- **What `Held` reads**: `fp` and `next_free` in the frame, the `RowSet` there, the `Mem`, the
`Run` and the `Vec<Lanes>`'s bytes, the blocks, the links' control bytes and full buckets, the
plan's reads, `TABLE`'s memory, the read-only data and the strings `ExecError::new` reads. -/
def HeldReads (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange (c.slot 92) 4 p ∨ InRange (c.slot 956) 4 p ∨ InRange c.rows 192 p ∨
    c.MemReads p ∨ InRange c.ra runBytes p ∨ InRange c.la 24 p ∨
    InRegions s.blocks p ∨ InRange s.hm.ctrl (s.hm.t.mask + 16) p ∨
    (∃ i ≤ s.hm.t.mask, (s.hm.t.ctrl i).toNat < 0x80 ∧ InRange (linkBucket s.hm.ctrl i) 32 p) ∨
    c.K.reads p ∨ Hints.TableMem s.tb p ∨ (∃ q ∈ roData, InRange q.1 q.2 p) ∨
    InRegions errConstRegions p

/-- What `Held` reads but `fp` and `next_free`: `HeldReads` but their slots (`92`, `956`). -/
def HeldReadsON (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange c.rows 192 p ∨
    c.MemReads p ∨ InRange c.ra runBytes p ∨ InRange c.la 24 p ∨
    InRegions s.blocks p ∨ InRange s.hm.ctrl (s.hm.t.mask + 16) p ∨
    (∃ i ≤ s.hm.t.mask, (s.hm.t.ctrl i).toNat < 0x80 ∧ InRange (linkBucket s.hm.ctrl i) 32 p) ∨
    c.K.reads p ∨ Hints.TableMem s.tb p ∨ (∃ q ∈ roData, InRange q.1 q.2 p) ∨
    InRegions errConstRegions p

/-- What `Held` reads but `fp`: `HeldReads` but `fp`'s slot (`92`). -/
def HeldReadsO (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange (c.slot 956) 4 p ∨ HeldReadsON c s p

omit [Host] in
theorem LS.mem_blocks {r : Region} :
    (r ∈ s.hm.blocks s.mem → r ∈ s.blocks) ∧ (r ∈ s.hs.block 40 → r ∈ s.blocks) ∧
      (r ∈ s.hc.block 4 → r ∈ s.blocks) ∧ (r ∈ rowSetBlocks s.rh → r ∈ s.blocks) ∧
      (r ∈ s.hk.block lanesBytes → r ∈ s.blocks) := by
  simp only [LS.blocks, List.mem_append]
  exact ⟨fun h ↦ .inl (.inl (.inl (.inl h))), fun h ↦ .inl (.inl (.inl (.inr h))),
    fun h ↦ .inl (.inl (.inr h)), fun h ↦ .inl (.inr h), fun h ↦ .inr h⟩

omit [Host] in
/-- **The taken streams and counts stay** where memory agrees on their blocks and the plan's
reads. -/
theorem takenAt_of_agree (h : TakenAt c s d)
    (hag : ∀ p, InRegions (s.hs.block 40) p ∨ InRegions (s.hc.block 4) p ∨ c.K.reads p →
      d'.get? p = d.get? p) : TakenAt c s d' := by
  obtain ⟨hsz, hst, hpc, hpl, hcnt⟩ := h
  refine ⟨hsz, fun i hi ↦ ⟨streamAt_of_agree (hst i hi).1 fun p hp ↦
      hag p (.inl (VecHdr.inBlock_of (by omega) hp)),
    c.K.entries_frame _ _ _ _ (hst i hi).2.1 fun p hp ↦ hag p (.inr (.inr hp)),
    (hst i hi).2.2.agree fun p hp ↦ hag p (.inl (VecHdr.inBlock_of (by omega) hp))⟩, hpc, hpl,
    fun i hi ↦ (hcnt i hi).of_agree fun j hj ↦ hag _ (.inr (.inl (VecHdr.inBlock (by omega) hj)))⟩

omit [Host] in
/-- A slot past another. -/
theorem Ctx.slot_shift (c : Ctx) (o k : Nat) : c.slot (o + k) = c.slot o + BitVec.ofNat 64 k := by
  unfold Ctx.slot; rw [BitVec.ofNat_add, BitVec.add_assoc]

omit [Host] in
theorem slotWords_offs {L : Nat} : ∀ w ∈ slotWords c s L, (w.1, w.2.1) ∈ c.slotOffs := by
  intro w hw
  unfold slotWords at hw
  rcases List.mem_append.mp hw with hw | hw
  swap
  · refine List.mem_append_right _ ?_
    unfold Ctx.pcWords at hw
    split at hw
    · exact absurd hw List.not_mem_nil
    · rename_i pc hpc
      rw [hpc]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp [pcOffs]
  refine List.mem_append_left _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

omit [Host] in
/-- **The fixed locals stay** where memory agrees on their bytes. -/
theorem Slots.of_agree {L : Nat} (h : Slots c s L d)
    (hag : ∀ p, slotBytes c p → d'.get? p = d.get? p) : Slots c s L d' := by
  obtain ⟨hw, ⟨ht, spc, sst, pops, h1, h2, h3, h4, hlt, hat⟩, s0, s1, s2, s3, s4, s5, s6⟩ := h
  have hsv : ∀ {k v : Nat}, k + 8 ≤ 56 → WordAt d (c.slot (2632 + k)) 8 v →
      WordAt d' (c.slot (2632 + k)) 8 v := fun hk hv ↦ by
    rw [c.slot_shift] at hv ⊢
    exact WordAt.of_agreeIn hv hk fun p hp ↦ hag p (.inr (.inr (.inr (.inr (.inr (.inr hp))))))
  refine ⟨fun w hw' ↦ (hw w hw').of_agree fun i hi ↦ hag _ (.inl ⟨_, slotWords_offs w hw',
      inRange_off0 hi⟩),
    ⟨wordAt_of_agree0 ht (le_refl _) fun p hp ↦ hag p (.inr (.inl hp)), spc, sst, pops,
      wordAt_of_agree0 h1 (le_refl _) fun p hp ↦ hag p (.inr (.inr (.inl hp))),
      wordAt_of_agree0 h2 (le_refl _) fun p hp ↦ hag p (.inr (.inr (.inr (.inl hp)))),
      wordAt_of_agree0 h3 (le_refl _) fun p hp ↦ hag p (.inr (.inr (.inr (.inr (.inl hp))))),
      wordAt_of_agree0 h4 (le_refl _) fun p hp ↦ hag p (.inr (.inr (.inr (.inr (.inr (.inl hp)))))),
      hlt, hat⟩,
    hsv (k := 0) (by decide) s0, hsv (k := 8) (by decide) s1, hsv (k := 16) (by decide) s2,
    hsv (k := 24) (by decide) s3, hsv (k := 32) (by decide) s4, hsv (k := 40) (by decide) s5,
    hsv (k := 48) (by decide) s6⟩

/-- The blocks besides the `Mem`'s: the taken streams', the counts', the rows' and the lanes'. -/
def LS.otherBlocks (s : LS) : List Region :=
  s.hs.block 40 ++ s.hc.block 4 ++ rowSetBlocks s.rh ++ s.hk.block lanesBytes

/-- **What `Held` reads besides the `Mem`** (its bytes, its blocks): `HeldReads` but those, the
links' static empty group where the table is empty. -/
def HeldReadsX (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange (c.slot 92) 4 p ∨ InRange (c.slot 956) 4 p ∨ InRange c.rows 192 p ∨
    InRange c.ra runBytes p ∨ InRange c.la 24 p ∨ InRegions s.otherBlocks p ∨
    (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) ∨
    c.K.reads p ∨ Hints.TableMem s.tb p ∨ (∃ q ∈ roData, InRange q.1 q.2 p) ∨
    InRegions errConstRegions p

/-- What `Held` reads besides the `Mem`, `fp` and `next_free`: `HeldReadsX` but their slots
(`92`, `956`). -/
def HeldReadsFN (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange c.rows 192 p ∨
    InRange c.ra runBytes p ∨ InRange c.la 24 p ∨ InRegions s.otherBlocks p ∨
    (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) ∨
    c.K.reads p ∨ Hints.TableMem s.tb p ∨ (∃ q ∈ roData, InRange q.1 q.2 p) ∨
    InRegions errConstRegions p

/-- What `Held` reads besides the `Mem` and `fp`: `HeldReadsX` but `fp`'s slot (`92`). -/
def HeldReadsF (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange (c.slot 956) 4 p ∨ HeldReadsFN c s p

omit [Host] in
theorem LS.blocks_eq (s : LS) : s.blocks = s.hm.blocks s.mem ++ s.otherBlocks := by
  simp only [LS.blocks, LS.otherBlocks, List.append_assoc]

/-- The `Mem`'s bytes no handler writes and `Held` reads: the program pointer (`728`) and, in a
pass, the conflict's pc (`764`). -/
def _root_.ProverX64V3Clmul.Execute.WalkMem.Ctx.MemKeep (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.ma + 728#64) 8 p ∨ (c.pc.isSome ∧ InRange (c.ma + 764#64) 4 p)

omit [Host] in
/-- Those bytes are the `Mem`'s. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Ctx.MemKeep.inMem {p : BitVec 64} (h : c.MemKeep p) :
    InRange c.ma memBytes p :=
  h.elim (inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide))
    fun h ↦ inRange_sub (o := 764) (N := 4) (M := memBytes) (by decide) h.2

omit [Host] in
/-- Those bytes are none of `max_count`'s (`760`), which a bump writes. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Ctx.MemKeep.not_max {p : BitVec 64} (h : c.MemKeep p)
    (hnw : NoWrap c.ma memBytes) : ¬ InRange (c.ma + 760#64) 4 p := by
  intro h1
  unfold NoWrap at hnw
  have hM : memBytes = 768 := rfl
  rw [hM] at hnw
  have e : ∀ k : Nat, k ≤ 764 → (c.ma + BitVec.ofNat 64 k).toNat = c.ma.toNat + k := fun k hk ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have e1 : (c.ma + 760#64).toNat = c.ma.toNat + 760 := e 760 (by decide)
  rw [inRange_iff (by rw [e1]; omega), e1] at h1
  rcases h with h | ⟨-, h⟩
  · have e2 : (c.ma + 728#64).toNat = c.ma.toNat + 728 := e 728 (by decide)
    rw [inRange_iff (by rw [e2]; omega), e2] at h; omega
  · have e2 : (c.ma + 764#64).toNat = c.ma.toNat + 764 := e 764 (le_refl _)
    rw [inRange_iff (by rw [e2]; omega), e2] at h; omega

/-- **`Held` with a new `Mem` value** `x` in the same blocks, a new `fp` `v` and a new `next_free`
`nf`: `Held` stays where memory agrees on what it reads besides the `Mem`, `fp` and `next_free`
(`HeldReadsFN`), the `Mem` in memory as `x` (`MemFullAt`), its program pointer (`728`) and the
conflict's pc (`764`) kept, `v` at
`fp`'s slot (`92`), `nf` at `next_free`'s (`956`). -/
theorem Held.of_memFpNf (H : Held c s d) (hk : Kept d d') {x : ProverAsm.Model.Execute.Mem GPow}
    (hM : MemFullAt d' c.ma s.hm x) (hb : s.hm.blocks x = s.hm.blocks s.mem)
    (hprog : ∀ p, c.MemKeep p → d'.get? p = d.get? p) {v nf : Nat}
    (hfp : WordAt d' (c.slot 92) 4 v) (hnf : WordAt d' (c.slot 956) 4 nf)
    (hag : ∀ p, HeldReadsFN c s p → d'.get? p = d.get? p) :
    Held c { s with mem := x, r := { s.r with fp := v, nextFree := nf } } d' := by
  have hbls : ({ s with mem := x, r := { s.r with fp := v, nextFree := nf } } : LS).blocks =
      s.blocks := by
    rw [LS.blocks_eq, LS.blocks_eq]; exact congrArg (· ++ _) hb
  have hregs : ({ s with mem := x, r := { s.r with fp := v, nextFree := nf } } : LS).regions c =
      s.regions c := by
    simp only [LS.regions, hbls]
  have hob : ∀ {l : List Region}, (∀ r ∈ l, r ∈ s.otherBlocks) → ∀ p, InRegions l p →
      d'.get? p = d.get? p := fun hl p hp ↦ hag p ((.inr (.inr (.inr
        (.inl (inRegions_mono hl hp))))))
  have hro : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p := fun p hp ↦
    hag p ((.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))
  have herr : ∀ p, InRegions errConstRegions p → d'.get? p = d.get? p := fun p hp ↦
    hag p ((.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))))
  have hreads : ∀ p, c.K.reads p → d'.get? p = d.get? p := fun p hp ↦
    hag p ((.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
  have hrows : ∀ p, InRange c.rows 192 p → d'.get? p = d.get? p := fun p hp ↦
    hag p (.inl hp)
  have hla : ∀ p, InRange c.la 24 p → d'.get? p = d.get? p := fun p hp ↦
    hag p ((.inr (.inr (.inl hp))))
  have ho : ∀ {r : Region}, (r ∈ s.hs.block 40 → r ∈ s.otherBlocks) ∧
      (r ∈ s.hc.block 4 → r ∈ s.otherBlocks) ∧ (r ∈ rowSetBlocks s.rh → r ∈ s.otherBlocks) ∧
      (r ∈ s.hk.block lanesBytes → r ∈ s.otherBlocks) := by
    intro r
    simp only [LS.otherBlocks, List.mem_append]
    exact ⟨fun h ↦ .inl (.inl (.inl h)), fun h ↦ .inl (.inl (.inr h)), fun h ↦ .inl (.inr h),
      fun h ↦ .inr h⟩
  have htaken : TakenAt c s d' := takenAt_of_agree H.taken fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact hob (fun r hr ↦ ho.1 hr) p hp
    · exact hob (fun r hr ↦ ho.2.1 hr) p hp
    · exact hreads p hp
  have hemp : EmptyGroupOk s.σ d' c.ma (s.regions c) := fun ctrl h1 h2 ↦ by
    -- The links' header is `hM`'s: its control pointer and mask are `hm`'s, the mask `0`; the
    -- group's 16 bytes, static, are as they were.
    have hc : ctrl = s.hm.ctrl := BitVec.eq_of_toNat_eq (wordAt_unique h1 hM.mem.links.hdr.ptr)
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := hM.mem.links.hdr.mask
    rw [e] at hmask
    have hm0 : s.hm.t.mask = 0 := (wordAt_unique h2 hmask).symm
    have hmask0 := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask0
    obtain ⟨hnw, hbt, hown, hgot, hap⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask0
    subst hc
    exact ⟨hnw, ProverX64V3Clmul.Hints.BytesAt.of_agree hbt fun i hi ↦ hag _ ((.inr
      (.inr (.inr (.inr (.inl ⟨hm0, inRange_off0 (by simpa using hi)⟩)))))), hown, hgot, hap⟩
  exact { H with
    mem := hM
    fp := hfp
    nextFree := hnf
    taken := htaken
    rows := rowSetAt_of_agree H.rows fun p hp ↦ hp.elim (hrows p)
      (hob (fun r hr ↦ ho.2.2.1 hr) p)
    lanes := VecHdrAt.of_agree H.lanes hla
    held := c.K.held_move _ _ _ _ _ _ _ _ H.held (fun i hi ↦ hrows _ (inRange_off0 hi))
      fun p hp ↦ hp.elim (hla p) fun ⟨r, hr, hp⟩ ↦ (List.mem_append.mp hr).elim
        (fun hr ↦ hob (fun r hr ↦ ho.2.2.1 hr) p ⟨r, hr, hp⟩)
        (fun hr ↦ hob (fun r hr ↦ ho.2.2.2 hr) p ⟨r, hr, hp⟩)
    places := runTaken_of_agree H.places fun p hp ↦ hag p ((.inr (.inl hp)))
    shared := c.K.shared_frame _ _ _ _ _ _ H.shared hreads
    prog := wordAt_of_agree0 H.prog (le_refl _) fun p hp ↦ hprog p (.inl hp)
    pcAt := fun pc hpc ↦ wordAt_of_agree0 (H.pcAt pc hpc) (le_refl _) fun p hp ↦
      hprog p (.inr ⟨by rw [hpc]; rfl, hp⟩)
    table := ProverX64V3Clmul.Hints.DlogTableAt.of_agree H.table fun p hp ↦
      hag p ((.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))
    live := hbls ▸ fun b hb ↦ ⟨(H.live b hb).1, fun i hi ↦ hk _ ((H.live b hb).2.1 i hi),
      (H.live b hb).2.2⟩
    mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
    disj := hregs ▸ H.disj
    notOwned := hregs ▸ H.notOwned
    got := hregs ▸ H.got
    offTable := hregs ▸ H.offTable
    consts := hregs ▸ H.consts
    vtable := hregs ▸ H.vtable
    ro := hregs ▸ H.ro
    reads := hregs ▸ H.reads
    readsOk := fun p hp ↦ ⟨(H.readsOk p hp).1, hk _ (H.readsOk p hp).2.1, (H.readsOk p hp).2.2⟩
    jt := fun k hp ↦ jtAt_of_agree (H.jt k hp) hro
    wconsts := walkConsts_of_agree H.wconsts hro
    roOk := fun q hq ↦ ⟨fun i hi ↦ hk _ ((H.roOk q hq).1 i hi), (H.roOk q hq).2⟩
    pos := hbls ▸ H.pos
    empty := ⟨hregs ▸ hemp, H.empty.2⟩
    stack := hbls ▸ H.stack
    errConsts := ⟨errBytesAt_of_agree H.errConsts.1 herr, hregs ▸ H.errConsts.2⟩ }

/-- **`Held` with a new `Mem` value** `x` in the same blocks and a new `fp` `v`: `Held` stays where
memory agrees on what it reads besides the `Mem` and `fp` (`HeldReadsF`), the `Mem` in memory as
`x` (`MemFullAt`), its program pointer (`728`) kept, `v` at `fp`'s slot (`92`). -/
theorem Held.of_memFp (H : Held c s d) (hk : Kept d d') {x : ProverAsm.Model.Execute.Mem GPow}
    (hM : MemFullAt d' c.ma s.hm x) (hb : s.hm.blocks x = s.hm.blocks s.mem)
    (hprog : ∀ p, c.MemKeep p → d'.get? p = d.get? p) {v : Nat}
    (hfp : WordAt d' (c.slot 92) 4 v) (hag : ∀ p, HeldReadsF c s p → d'.get? p = d.get? p) :
    Held c { s with mem := x, r := { s.r with fp := v } } d' :=
  H.of_memFpNf hk hM hb hprog hfp
    (wordAt_of_agree0 H.nextFree (le_refl _) fun p hp ↦ hag p (.inl hp)) fun p hp ↦ hag p (.inr hp)

/-- **`Held` with a new `Mem` value** `x` in the same blocks: `Held` stays where memory agrees on
what it reads besides the `Mem` (`HeldReadsX`), the `Mem` in memory as `x` (`MemFullAt`), its
program pointer (`728`) kept. -/
theorem Held.of_mem (H : Held c s d) (hk : Kept d d') {x : ProverAsm.Model.Execute.Mem GPow}
    (hM : MemFullAt d' c.ma s.hm x) (hb : s.hm.blocks x = s.hm.blocks s.mem)
    (hprog : ∀ p, c.MemKeep p → d'.get? p = d.get? p)
    (hag : ∀ p, HeldReadsX c s p → d'.get? p = d.get? p) :
    Held c { s with mem := x } d' :=
  H.of_memFp hk hM hb hprog (wordAt_of_agree0 H.fp (le_refl _) fun p hp ↦ hag p (.inl hp))
    fun p hp ↦ hag p (.inr hp)

omit [Host] in
/-- The `Mem`'s program pointer's bytes are among those `MemFullAt` reads. -/
theorem memRead_prog {ma p : BitVec 64} (hnw : NoWrap ma memBytes) (hp : InRange (ma + 728#64) 8 p) :
    MemRead ma p := by
  unfold NoWrap at hnw
  have hM : memBytes = 768 := rfl
  rw [hM] at hnw
  have h7 : (ma + 728#64).toNat = ma.toNat + 728 := by
    rw [BitVec.toNat_add, show (728#64).toNat = 728 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [inRange_iff (by rw [h7]; omega), h7] at hp
  exact .inl (by rw [inRange_iff (by omega)]; omega)

/-- **`Held` with a new `fp` `v` and a new `next_free` `nf`** stays where memory agrees on what it
reads but `fp` and `next_free` (`HeldReadsON`), none of it unmapped, `v` at `fp`'s slot (`92`),
`nf` at `next_free`'s (`956`). -/
theorem Held.of_agreeFpNf (H : Held c s d) (hk : Kept d d') {v nf : Nat}
    (hfp : WordAt d' (c.slot 92) 4 v) (hnf : WordAt d' (c.slot 956) 4 nf)
    (hag : ∀ p, HeldReadsON c s p → d'.get? p = d.get? p) :
    Held c { s with r := { s.r with fp := v, nextFree := nf } } d' := by
  have hM := memFullAt_of_agree H.mem fun p hp ↦ hag p (by
    rcases hp with hp | hp | hp | hp
    · exact .inr (.inl (.inl hp))
    · exact .inr (.inr (.inr (.inr (.inl (inRegions_mono
        (fun r hr ↦ LS.mem_blocks.1 hr) hp)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hp)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
  refine Held.of_memFpNf (x := s.mem) H hk hM rfl (fun p hp ↦ hag p (.inr (.inl (hp.imp_left
    (memRead_prog (H.disj.1 (c.ma, memBytes) (List.mem_append_left _ (by simp [Ctx.fixedRegs]))))))))
    hfp hnf
    fun p hp ↦ hag p ?_
  rcases hp with hp | hp | hp | hp | ⟨hm0, hp⟩ | hp | hp | hp | hp
  · exact .inl hp
  · exact .inr (.inr (.inl hp))
  · exact .inr (.inr (.inr (.inl hp)))
  · refine .inr (.inr (.inr (.inr (.inl (inRegions_mono (fun r hr ↦ ?_) hp)))))
    rw [LS.blocks_eq]; exact List.mem_append_right _ hr
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by rw [hm0]; exact hp))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))))

/-- **`Held` with a new `fp` `v`** stays where memory agrees on what it reads but `fp`
(`HeldReadsO`), none of it unmapped, `v` at `fp`'s slot (`92`). -/
theorem Held.of_agreeFp (H : Held c s d) (hk : Kept d d') {v : Nat}
    (hfp : WordAt d' (c.slot 92) 4 v) (hag : ∀ p, HeldReadsO c s p → d'.get? p = d.get? p) :
    Held c { s with r := { s.r with fp := v } } d' :=
  H.of_agreeFpNf hk hfp (wordAt_of_agree0 H.nextFree (le_refl _) fun p hp ↦ hag p (.inl hp))
    fun p hp ↦ hag p (.inr hp)

/-- **`Held` stays** where memory agrees on what it reads (`HeldReads`), none of it unmapped. -/
theorem Held.of_agree (H : Held c s d) (hk : Kept d d')
    (hag : ∀ p, HeldReads c s p → d'.get? p = d.get? p) : Held c s d' :=
  H.of_agreeFp hk (wordAt_of_agree0 H.fp (le_refl _) fun p hp ↦ hag p (.inl hp))
    fun p hp ↦ hag p (.inr hp)

/-- **The rows, the lanes' header and the steps stay** where memory agrees on what `Held` reads. -/
theorem Held.objs_of_agree (H : Held c s d) (hag : ∀ p, HeldReads c s p → d'.get? p = d.get? p) :
    RowSetAt d' c.rows s.rh ∧ VecHdrAt d' c.la s.hk s.ks.size ∧
      c.K.Held d' c.rows c.la s.es s.ks (rowSetBlocks s.rh ++ s.hk.block lanesBytes) := by
  have hb : ∀ {y : Region}, y ∈ s.blocks → ∀ p, InRange y.1 y.2 p → d'.get? p = d.get? p := fun hy p hp ↦
    hag p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hy, hp⟩)))))))
  have hrows : ∀ p, InRange c.rows 192 p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inr (.inr (.inl hp)))
  have hla : ∀ p, InRange c.la 24 p → d'.get? p = d.get? p := fun p hp ↦
    hag p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
  exact ⟨rowSetAt_of_agree H.rows fun p hp ↦ hp.elim (hrows p) fun ⟨_, hy, hpy⟩ ↦
      hb (LS.mem_blocks.2.2.2.1 hy) p hpy, ProverX64V3Clmul.Hints.VecHdrAt.of_agree H.lanes hla,
    c.K.held_move _ _ _ _ _ _ _ _ H.held (fun i hi ↦ hrows _ (inRange_off0 hi)) fun p hp ↦
      hp.elim (hla p) fun ⟨_, hr, hp⟩ ↦ (List.mem_append.1 hr).elim
        (fun hr ↦ hb (LS.mem_blocks.2.2.2.1 hr) p hp) fun hr ↦ hb (LS.mem_blocks.2.2.2.2 hr) p hp⟩

/-- The callee-saved registers are kept (nothing is said of memory). -/
abbrev SavedRegs (m m' : MachineData) : Prop := SavedOff (fun _ ↦ True) m m'

omit [Host] in
theorem _root_.ProverAsm.Runtime.SavedOff.savedRegs {R : BitVec 64 → Prop} {m m' : MachineData} (h : SavedOff R m m') :
    SavedRegs m m' := ⟨h.1, fun _ h ↦ (h trivial).elim⟩

/-- The fixed regions stay mapped across a run that may release only the runtime's own memory. -/
theorem Held.fixed_kept (H : Held c s d) (hk : KeptOff s.σ.own d d') : ∀ r ∈ c.fixedRegs, Mapped d' r.1 r.2 :=
  fun r hr i hi ↦ hk _ (H.notOwned _ ⟨r, List.mem_append_left _ hr, inRange_off0 hi⟩) (H.mapped r hr i hi)


/-- **Writes inside the fixed regions are a runtime frame** with nothing given. -/
theorem On.frame_of_fixed {L : Nat} {m m' : MachineData} (h : On c s L m) (hk : Kept m.dmem m'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions c.fixedRegs p) :
    KeccakGkr.Frame c.rt s.σ s.σ W (fun _ ↦ False) m m' := by
  obtain ⟨-, hinv, hla, -, hgot, -⟩ := h.rt
  have hin : ∀ p, W p → InRegions (s.regions c) p := fun p hp ↦
    inRegions_mono (fun r hr ↦ List.mem_append_left _ hr) (hW p hp)
  refine ⟨fun p _ ↦ hk p, c.rt.inv_frame _ _ _ hinv fun p hp ↦ hs p fun hw ↦ h.held.notOwned p (hin p hw) hp,
    ⟨hla.1, hla.2.1, fun b hb ↦ ?_⟩, fun p hp ↦ hs p fun hw ↦ hp (.inr (.inl hw)),
    fun p hp ↦ .inl hp, ⟨fun l hl ↦ ⟨(hgot.1 l hl).1.of_agree fun i hi ↦ hs _ fun hw ↦ ?_,
      (hgot.1 l hl).2⟩, hgot.2⟩, rfl, rfl⟩
  · obtain ⟨hm, hnw, h0, hlt⟩ := hla.2.2 b hb
    exact ⟨fun i hi ↦ hk _ (hm i hi), hnw, h0, hlt⟩
  · obtain ⟨r, hr, hp⟩ := hin _ hw
    exact h.held.got r hr l hl i hi hp

omit [Host] in
/-- A byte of two apart ranges is in at most one. -/
theorem not_inRange_of_apart {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (hq : InRange a n q) : ¬ InRange b k q := fun hq' ↦ by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at hq; rw [inRange_iff hb] at hq'
  unfold Apart at h
  omega

/-- **A byte of a region of the loop's is none of the strings `ExecError::new` reads.** -/
theorem Held.err_off (H : Held c s d) {r : Region} (hr : r ∈ s.regions c) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ InRegions errConstRegions p := by
  rintro ⟨q, hq, hpq⟩
  obtain ⟨hnwq, -, hapq, -⟩ := H.errConsts.2 q hq
  exact not_inRange_of_apart (hapq r hr) (H.disj.1 r hr) hnwq hp hpq

/-- **The strings `ExecError::new` reads, for a call from the loop** (RSP `R - 8`, `S` bytes of
stack): `ErrConstsAt`. -/
theorem Held.errConstsAt {m : MachineData} (H : Held c s m.dmem) (hrsp : rspOf m = c.R - 8#64) :
    ErrConstsAt s.σ m c.S := by
  have e : rspOf m - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  refine ⟨H.errConsts.1, fun r hr ↦ ?_⟩
  obtain ⟨hnw, hno, -, -, hst⟩ := H.errConsts.2 r hr
  exact ⟨hnw, by rw [e]; exact hst, hno⟩

/-- **Memory apart from the loop's regions is kept** by writes inside the frame. -/
theorem On.agree_frame {L : Nat} {m m' : MachineData} (h : On c s L m) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → InRegions c.fixedRegs p) :
    ∀ (a : BitVec 64) (n : Nat), (∀ r ∈ s.regions c, Apart a n r.1 r.2) → NoWrap a n →
      ∀ p, InRange a n p → m'.dmem.get? p = m.dmem.get? p := by
  intro a n hap hnw p hp
  refine hs _ fun hw ↦ ?_
  obtain ⟨r, hr, hin⟩ := hW _ hw
  exact not_inRange_of_apart (hap r (List.mem_append_left _ hr)) hnw (h.fixed_noWrap hr) hp hin

/-- The `Mem`'s debug hint name (`744`, 16 bytes), which the hint loop writes and `MemFullAt` does
not read. -/
def Ctx.hintName (c : Ctx) : Region := (c.ma + 744#64, 16)

/-- **The `Mem`'s bytes the loop writes and `Held` does not read**: the hint name and, in the
head's tests, the pc a conflict reports (`764`, `u32`), which the head writes. -/
def Ctx.memScratch (c : Ctx) (p : BitVec 64) : Prop :=
  InRange c.hintName.1 c.hintName.2 p ∨ (c.pc = none ∧ InRange (c.ma + 764#64) 4 p)

omit [Host] in
/-- Frame bytes and the hint name's are in the fixed regions. -/
theorem Ctx.frame_or_name (c : Ctx) {p : BitVec 64}
    (h : InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) :
    InRegions c.fixedRegs p := by
  rcases h with h | h
  · exact ⟨c.frameReg, by simp [Ctx.fixedRegs], h⟩
  · refine ⟨(c.ma, memBytes), by simp [Ctx.fixedRegs], ?_⟩
    rcases h with h | h
    · exact inRange_sub (o := 744) (N := 16) (M := memBytes) (by decide) h
    · exact inRange_sub (o := 764) (N := 4) (M := memBytes) (by decide) h.2

/-- **The loop's state with a new `fp` `v` and a new `next_free` `nf`** stays when memory changed
only in the fixed regions, off what `Held` reads but `fp` and `next_free` and off the fixed locals,
`v` at `fp`'s slot (`92`), `nf` at `next_free`'s (`956`), RSP back at `R`. -/
theorem On.of_fixedFpNf {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions c.fixedRegs p ∧ ¬ HeldReadsON c s p ∧ ¬ slotBytes c p) {v nf : Nat}
    (hfp : WordAt m'.dmem (c.slot 92) 4 v) (hnf : WordAt m'.dmem (c.slot 956) 4 nf) :
    On c { s with r := { s.r with fp := v, nextFree := nf } } L m' := by
  have hr : rspOf m' = rspOf m := hrsp.trans h.rsp.symm
  have hf := h.frame_of_fixed hk hs fun p hp ↦ (hW p hp).1
  have hfr := h.agree_frame hs fun p hp ↦ (hW p hp).1
  obtain ⟨hc, hv, hvo, hco⟩ := h.consts
  refine ⟨hrsp, h.align, hdf, ProverX64V3Clmul.KeccakGkr.RtPre.of_frame h.rt hf hr (le_refl _)
      fun _ h ↦ h.elim, ⟨?_, ?_, ?_, hco⟩, ?_,
    h.held.of_agreeFpNf hk hfp hnf fun p hp ↦ hs p fun hw ↦ (hW p hw).2.1 hp,
    h.slots.of_agree fun p hp ↦ hs p fun hw ↦ (hW p hw).2.2 hp⟩
  · exact Hints.HintsConsts.of_agree hc (fun p hp ↦ by
      rcases hp with ⟨l, hl, hp⟩ | hp | hp
      · exact hfr _ _ (fun r hr ↦ (h.held.consts r hr).1 l hl) (hc.1 l hl).2.2.1 p hp
      · exact hfr _ _ (fun r hr ↦ (h.held.consts r hr).2.1) hc.2.2.1 p hp
      · exact hfr _ _ (fun r hr ↦ (h.held.consts r hr).2.2) hc.2.1.2.1.2.1 p hp)
      h.rt.1.1 (by rw [hr]; exact h.rt.1.1) (by rw [hr]) (by rw [hr])
  · exact ⟨hv.1.of_agree fun i hi ↦ hfr _ _ (fun r hr ↦ h.held.vtable r hr) hv.2 _
      (inRange_off0 hi), hv.2⟩
  · unfold Hints.VtableOffStack Hints.ConstArea; rw [hr]; exact hvo
  · unfold Hints.TableOffStack Hints.TableBlocksOffStack; rw [hr]; exact h.tableOff

/-- **The loop's state with a new `fp` `v`** stays when memory changed only in the fixed regions,
off what `Held` reads but `fp` and off the fixed locals, `v` at `fp`'s slot (`92`), RSP back at
`R`. -/
theorem On.of_fixedFp {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions c.fixedRegs p ∧ ¬ HeldReadsO c s p ∧ ¬ slotBytes c p) {v : Nat}
    (hfp : WordAt m'.dmem (c.slot 92) 4 v) :
    On c { s with r := { s.r with fp := v } } L m' :=
  h.of_fixedFpNf hrsp hdf hk hs (fun p hp ↦ ⟨(hW p hp).1, fun ho ↦ (hW p hp).2.1 (.inr ho),
    (hW p hp).2.2⟩) hfp
    (wordAt_of_agree0 h.held.nextFree (le_refl _) fun p hp ↦ hs p fun hw ↦ (hW p hw).2.1 (.inl hp))

/-- **The loop's state stays** when memory changed only in the fixed regions, off what `Held`
reads and off the fixed locals, RSP back at `R`. -/
theorem On.of_fixed {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions c.fixedRegs p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p) :
    On c s L m' :=
  h.of_fixedFp hrsp hdf hk hs
    (fun p hp ↦ ⟨(hW p hp).1, fun ho ↦ (hW p hp).2.1 (.inr ho), (hW p hp).2.2⟩)
    (wordAt_of_agree0 h.held.fp (le_refl _) fun p hp ↦ hs p fun hw ↦ (hW p hw).2.1 (.inl hp))

/-- **The loop's state stays** when memory changed only in frame bytes and the `Mem`'s scratch
bytes, off what `Held` reads and off the fixed locals (a handler's own spills), RSP back at `R`. -/
theorem On.of_frame {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p) :
    On c s L m' :=
  h.of_fixed hrsp hdf hk hs fun p hp ↦ ⟨c.frame_or_name (hW p hp).1, (hW p hp).2⟩

/-! ## A handler's spills -/

omit [Host] in
/-- A byte past `ctrl - x` by the offset of `p` past `ctrl` plus `x`. -/
theorem sub_back {p ctrl : BitVec 64} {x : Nat} :
    p - (ctrl - BitVec.ofNat 64 x) = (p - ctrl) + BitVec.ofNat 64 x := by abel

omit [Host] in
/-- **The links' control bytes and full buckets lie in its block**, the table allocated. -/
theorem links_inBlock {ctrl p : BitVec 64} {mask : Nat} (hm : mask ≠ 0)
    (hnw : ∀ r ∈ HashTable.block 32 ctrl mask, NoWrap r.1 r.2)
    (hp : InRange ctrl (mask + 16) p ∨ ∃ i ≤ mask, InRange (linkBucket ctrl i) 32 p) :
    InRegions (HashTable.block 32 ctrl mask) p := by
  have hoff : HashTable.ctrlOff 32 (mask + 1) = 32 * (mask + 1) := by
    unfold HashTable.ctrlOff; omega
  have hb : HashTable.block 32 ctrl mask =
      [(ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 32 * (mask + 1) + mask + 1 + 16)] := by
    simp only [HashTable.block, hm, ite_false, hoff]
  rw [hb] at hnw ⊢
  have hn := hnw _ List.mem_cons_self
  unfold NoWrap at hn
  simp only at hn
  refine ⟨_, List.mem_cons_self, ?_⟩
  unfold InRange
  rcases hp with hp | ⟨i, hi, hp⟩
  · -- `p` is `(p - ctrl)` past `ctrl`, `32 (mask + 1)` past the block's start.
    unfold InRange at hp
    rw [sub_back, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 32 * (mask + 1)) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · -- Bucket `i` starts `32 (mask - i)` past the block's start.
    unfold InRange linkBucket at hp
    have e : p - (ctrl - BitVec.ofNat 64 (32 * (mask + 1))) =
        (p - (ctrl - BitVec.ofNat 64 (32 * (i + 1)))) + BitVec.ofNat 64 (32 * (mask - i)) := by
      rw [show 32 * (mask + 1) = 32 * (i + 1) + 32 * (mask - i) by omega, BitVec.ofNat_add]
      abel
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 32 * (mask - i)) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- A byte of a fixed region is in no block the loop holds. -/
theorem Held.fixed_not_block {d : DataMem} (H : Held c s d) {r : Region} (hr : r ∈ c.fixedRegs)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : ¬ InRegions s.blocks p := by
  rintro ⟨b, hb, hin⟩
  obtain ⟨hnw, hpw⟩ := H.disj
  unfold LS.regions at hnw hpw
  exact not_inRange_of_apart ((List.pairwise_append.mp hpw).2.2 r hr b hb)
    (hnw _ (List.mem_append_left _ hr)) (hnw _ (List.mem_append_right _ hb)) hp hin

/-- **A byte of the frame, the result or the `Mem` (fixed regions `0` to `2`), off the rows' 192
bytes and, in the `Mem`, off what `MemFullAt` reads, is not one `Held` reads but `fp` and
`next_free`.** -/
theorem On.not_heldReadsON_of_fixed {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    {i0 : Nat} {r0 : Region} (hi0 : c.fixedRegs[i0]? = some r0) (hi : i0 ≤ 2)
    (hp0 : InRange r0.1 r0.2 p) (hmem : i0 = 2 → ¬ c.MemReads p)
    (hrows : ¬ InRange c.rows 192 p) : ¬ HeldReadsON c s p := by
  have H := h.held
  have h0r : r0 ∈ c.fixedRegs := List.mem_of_getElem? hi0
  have hnw0 : NoWrap r0.1 r0.2 := h.fixed_noWrap h0r
  have hr0 : r0 ∈ s.regions c := List.mem_append_left _ h0r
  have hfx : ∀ j r, j ≠ i0 → c.fixedRegs[j]? = some r → ¬ InRange r.1 r.2 p := fun j r hj hr hin ↦
    not_inRange_of_apart (h.fixed_apart (Ne.symm hj) hi0 hr) hnw0
      (h.fixed_noWrap (List.mem_of_getElem? hr)) hp0 hin
  have hap : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart r0.1 r0.2 a n → ¬ InRange a n p :=
    fun ha hap ↦ not_inRange_of_apart hap hnw0 ha hp0
  have hblk : ¬ InRegions s.blocks p := H.fixed_not_block h0r hp0
  have hhb : ∀ r ∈ s.hm.blocks s.mem, r ∈ s.blocks := fun r hr ↦ LS.mem_blocks.1 hr
  have hlinks : s.hm.t.mask ≠ 0 →
      (InRange s.hm.ctrl (s.hm.t.mask + 16) p ∨ ∃ i ≤ s.hm.t.mask,
        InRange (linkBucket s.hm.ctrl i) 32 p) → False := fun hm hq ↦ by
    have hin : ∀ r ∈ HashTable.block 32 s.hm.ctrl s.hm.t.mask, r ∈ s.blocks := fun r hr ↦
      hhb r (by simp only [MemHdrs.blocks, List.mem_append]; exact .inl (.inl (.inl (.inr hr))))
    exact hblk (inRegions_mono hin (links_inBlock hm
      (fun r hr ↦ H.disj.1 r (List.mem_append_right _ (hin r hr))) hq))
  -- The links' static empty group, where the table is empty.
  have hempty : s.hm.t.mask = 0 → NoWrap s.hm.ctrl 16 ∧
      BytesAt m.dmem s.hm.ctrl (List.replicate 16 0xFF) ∧ Apart s.hm.ctrl 16 r0.1 r0.2 := by
    intro hm0
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨hnw, hbt, -, -, hapE⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
    exact ⟨hnw, hbt, hapE r0 hr0⟩
  rintro (h1 | h1 | h1 | h1 | h1 | h1 | ⟨i, hi, hfull, h1⟩ | h1 | h1 | ⟨q, hq, h1⟩ | ⟨q, hq, h1⟩)
  · exact hrows h1
  · -- The `Mem`'s bytes but its scratch bytes.
    by_cases h2 : i0 = 2
    · exact hmem h2 h1
    · refine hfx 2 _ (Ne.symm h2) rfl ?_
      rcases h1 with (h1 | h1) | ⟨-, h1⟩
      · exact inRange_mono (by decide : 744 ≤ memBytes) h1
      · exact inRange_sub (o := 760) (N := 4) (M := memBytes) (by decide) h1
      · exact inRange_sub (o := 764) (N := 4) (M := memBytes) (by decide) h1
  · exact hfx 3 _ (by omega) rfl h1
  · exact hfx 4 _ (by omega) rfl h1
  · exact hblk h1
  · by_cases hm0 : s.hm.t.mask = 0
    · obtain ⟨hnw, -, hapE⟩ := hempty hm0
      rw [hm0, Nat.zero_add] at h1
      exact not_inRange_of_apart hapE hnw hnw0 h1 hp0
    · exact hlinks hm0 (.inl h1)
  · by_cases hm0 : s.hm.t.mask = 0
    · -- The empty table's one bucket is `EMPTY` (`0xFF`), not full.
      obtain ⟨-, hbt, -⟩ := hempty hm0
      have hc := H.mem.mem.links.hdr.ctrlBytes 0 (by omega)
      have hb := hbt 0 (by simp)
      rw [hb] at hc
      obtain rfl : i = 0 := by omega
      rw [← Option.some_inj.mp hc] at hfull
      exact absurd hfull (by decide)
    · exact hlinks hm0 (.inr ⟨i, hi, h1⟩)
  · exact H.reads p ⟨r0, hr0, hp0⟩ h1
  · obtain ⟨hT, hTb⟩ := H.offTable r0 hr0
    rcases h1 with h1 | ⟨hb, htb, b, hb', h1⟩
    · exact hap H.table.2.1 hT h1
    · have ht := H.table
      unfold Hints.DlogTableAt at ht
      rw [htb] at ht
      exact hap (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb')) (hTb hb htb b hb') h1
  · exact hap (H.roOk q hq).2.1 (H.ro r0 hr0 q hq) h1
  · exact H.err_off hr0 hp0 ⟨q, hq, h1⟩

/-- **A byte of the frame, the result or the `Mem` (fixed regions `0` to `2`), off `next_free`,
the rows' 192 bytes and, in the `Mem`, off what `MemFullAt` reads, is not one `Held` reads but
`fp`.** -/
theorem On.not_heldReadsO_of_fixed {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    {i0 : Nat} {r0 : Region} (hi0 : c.fixedRegs[i0]? = some r0) (hi : i0 ≤ 2)
    (hp0 : InRange r0.1 r0.2 p) (hmem : i0 = 2 → ¬ c.MemReads p)
    (h956 : ¬ InRange (c.slot 956) 4 p) (hrows : ¬ InRange c.rows 192 p) :
    ¬ HeldReadsO c s p :=
  fun h1 ↦ h1.elim h956 (h.not_heldReadsON_of_fixed hi0 hi hp0 hmem hrows)

/-- **A byte of the frame, the result or the `Mem` (fixed regions `0` to `2`), off `fp`,
`next_free`, the rows' 192 bytes and, in the `Mem`, off what `MemFullAt` reads, is not one `Held`
reads.** -/
theorem On.not_heldReads_of_fixed {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    {i0 : Nat} {r0 : Region} (hi0 : c.fixedRegs[i0]? = some r0) (hi : i0 ≤ 2)
    (hp0 : InRange r0.1 r0.2 p) (hmem : i0 = 2 → ¬ c.MemReads p)
    (h92 : ¬ InRange (c.slot 92) 4 p) (h956 : ¬ InRange (c.slot 956) 4 p)
    (hrows : ¬ InRange c.rows 192 p) : ¬ HeldReads c s p :=
  fun h1 ↦ h1.elim h92 (h.not_heldReadsO_of_fixed hi0 hi hp0 hmem h956 hrows)

omit [Host] in
/-- The `Mem`'s scratch bytes are none `Held` reads there. -/
theorem Ctx.memScratch_not_read (c : Ctx) (hnw : NoWrap c.ma memBytes) {p : BitVec 64}
    (hp : c.memScratch p) : ¬ c.MemReads p := by
  intro h1
  unfold NoWrap at hnw
  have hnw' : c.ma.toNat + 768 ≤ 2 ^ 64 := hnw
  have hlt : ∀ k : Nat, k ≤ 764 → (c.ma + BitVec.ofNat 64 k).toNat = c.ma.toNat + k :=
    fun k hk ↦ by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have hn : (c.ma + 744#64).toNat = c.ma.toNat + 744 := hlt 744 (by decide)
  have hn4 : (c.ma + 764#64).toNat = c.ma.toNat + 764 := hlt 764 (le_refl _)
  have hpN : c.ma.toNat + 744 ≤ p.toNat ∧ p.toNat < c.ma.toNat + 760 ∨
      c.pc = none ∧ c.ma.toNat + 764 ≤ p.toNat ∧ p.toNat < c.ma.toNat + 768 := by
    unfold Ctx.memScratch Ctx.hintName at hp
    rcases hp with hp | ⟨hno, hp⟩
    · rw [inRange_iff (by rw [hn]; omega), hn] at hp; omega
    · rw [inRange_iff (by rw [hn4]; omega), hn4] at hp; exact .inr ⟨hno, by omega⟩
  rcases h1 with h1 | ⟨hsome, h1⟩
  swap
  · rw [inRange_iff (by rw [hn4]; omega), hn4] at h1
    rcases hpN with hpN | ⟨hno, -⟩
    · omega
    · rw [hno] at hsome; exact absurd hsome (by decide)
  replace hpN : c.ma.toNat + 744 ≤ p.toNat ∧ p.toNat < c.ma.toNat + 760 ∨
      c.ma.toNat + 764 ≤ p.toNat ∧ p.toNat < c.ma.toNat + 768 := hpN.imp_right (·.2)
  rcases h1 with h1 | h1
  · rw [inRange_iff (by omega)] at h1; omega
  · have hn' : (c.ma + 760#64).toNat = c.ma.toNat + 760 := hlt 760 (by decide)
    rw [inRange_iff (by rw [hn']; omega), hn'] at h1; omega

/-- **A frame byte or one of the `Mem`'s scratch bytes, off `fp`, `next_free` and the rows' 192
bytes, is not one `Held` reads.** -/
theorem On.not_heldReads {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    (hp : InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p)
    (h92 : ¬ InRange (c.slot 92) 4 p) (h956 : ¬ InRange (c.slot 956) 4 p)
    (hrows : ¬ InRange c.rows 192 p) : ¬ HeldReads c s p := by
  rcases hp with hp | hp
  · exact h.not_heldReads_of_fixed (i0 := 0) rfl (by decide) hp (fun h ↦ absurd h (by decide)) h92 h956 hrows
  · refine h.not_heldReads_of_fixed (i0 := 2) rfl (le_refl _) ?_
      (fun _ ↦ c.memScratch_not_read (h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])) hp) h92 h956 hrows
    rcases hp with hp | hp
    · exact inRange_sub (o := 744) (N := 16) (M := memBytes) (by decide) hp
    · exact inRange_sub (o := 764) (N := 4) (M := memBytes) (by decide) hp.2

/-- A byte of the result is none of the frame's. -/
theorem On.res_not_frame {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    (hp : InRange c.res walkResBytes p) : ¬ InRange (c.R - 8#64) frameBytes p :=
  fun hf ↦ not_inRange_of_apart (h.fixed_apart (i := 1) (j := 0) (by decide) rfl rfl)
    (h.fixed_noWrap (r := (c.res, walkResBytes)) (by simp [Ctx.fixedRegs])) h.frame_noWrap hp hf

omit [Host] in
/-- A frame slot `o` of `n` bytes is frame bytes. -/
theorem Ctx.slot_in_frame (c : Ctx) {o n : Nat} (hle : o + 8 + n ≤ frameBytes) {p : BitVec 64}
    (hp : InRange (c.slot o) n p) : InRange (c.R - 8#64) frameBytes p := by
  have ha : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by simpa using c.slot_add o 0
  rw [ha] at hp
  exact inRange_sub hle hp

/-- **A byte of the result is not one `Held` reads.** -/
theorem On.res_not_heldReads {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    (hp : InRange c.res walkResBytes p) : ¬ HeldReads c s p :=
  h.not_heldReads_of_fixed (i0 := 1) (r0 := (c.res, walkResBytes)) rfl (by decide) hp
    (fun h ↦ absurd h (by decide))
    (fun h1 ↦ h.res_not_frame hp (c.slot_in_frame (o := 92) (n := 4) (by decide) h1))
    (fun h1 ↦ h.res_not_frame hp (c.slot_in_frame (o := 956) (n := 4) (by decide) h1))
    (fun h1 ↦ h.res_not_frame hp (c.slot_in_frame (o := 1488) (n := 192) (by decide) h1))

/-- **The loop's state stays after writes to the result** (an error copied there), RSP back at
`R`. -/
theorem On.of_res {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRange c.res walkResBytes)) : On c s L m' := by
  have hnw := h.frame_noWrap
  have hmem : (c.res, walkResBytes) ∈ c.fixedRegs :=
    List.mem_cons_of_mem _ List.mem_cons_self
  refine h.of_fixed hrsp hdf hk hs fun p hp ↦ ⟨⟨_, hmem, hp⟩,
    h.res_not_heldReads hp, fun hl ↦ h.res_not_frame hp ?_⟩
  obtain ⟨r, hr, h1, h2⟩ := local_range (hl := false) hnw (.inl hl)
  have hle := localRanges_le false r hr
  unfold NoWrap at hnw
  rw [inRange_iff hnw]
  omega

/-- **The loop's state stays after a handler's spills**: memory changed only in frame bytes and
the hint name's, off `fp`, `next_free`, the rows and the fixed locals, RSP back at `R`. -/
theorem On.of_spills {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ InRange (c.slot 92) 4 p ∧ ¬ InRange (c.slot 956) 4 p ∧ ¬ InRange c.rows 192 p ∧
      ¬ slotBytes c p) :
    On c s L m' :=
  h.of_frame hrsp hdf hk hs fun p hp ↦ let ⟨h1, h2, h3, h4, h5⟩ := hW p hp
    ⟨h1, h.not_heldReads h1 h2 h3 h4, h5⟩


/-- **The `Mem` as its callees take it** (`MemHeld`), from `Held`. -/
theorem Held.memHeld (H : Held c s d) : MemHeld s.σ d c.ma s.hm s.mem s.tb := by
  have hsub : (memRegions c.ma s.hm s.mem).Sublist (s.regions c) := by
    have h1 : [(c.ma, memBytes)].Sublist c.fixedRegs := by
      simp [Ctx.fixedRegs]
    have h2 : (s.hm.blocks s.mem).Sublist s.blocks := by
      rw [LS.blocks_eq]; exact List.sublist_append_left _ _
    exact h1.append h2
  have hm : ∀ r ∈ memRegions c.ma s.hm s.mem, r ∈ s.regions c := fun r hr ↦ hsub.subset hr
  have hb : ∀ r ∈ s.hm.blocks s.mem, r ∈ s.blocks := fun r hr ↦ LS.mem_blocks.1 hr
  exact ⟨H.mem, H.mapped (c.ma, memBytes) (by simp [Ctx.fixedRegs]), fun b hb' ↦ H.live b (hb b hb'),
    H.table, ⟨fun r hr ↦ H.disj.1 r (hm r hr), H.disj.2.sublist hsub⟩,
    fun p hp ↦ H.notOwned p (inRegions_mono hm hp), fun r hr ↦ H.got r (hm r hr),
    fun r hr ↦ H.offTable r (hm r hr), fun r hr ↦ H.consts r (hm r hr),
    fun r hr ↦ H.vtable r (hm r hr), fun b hb' ↦ H.pos b (hb b hb'), H.memLiveOff,
    ⟨fun ctrl h1 h2 ↦ let ⟨a, b, c', d', e⟩ := H.empty.1 ctrl h1 h2; ⟨a, b, c', d', fun r hr ↦ e r (hm r hr)⟩,
      H.empty.2⟩⟩

/-- **A call on the `Mem` from the loop**: at the callee's entry (RSP `R - 8`, its return address
pushed), memory changed since `m0` only in frame bytes off what `Held` reads, the callee's
precondition holds with the loop's callee stack `S`. -/
theorem On.memCallPre {L : Nat} {m0 m : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk : Kept m0.dmem m.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m0.dmem m.dmem W)
    (hW : ∀ p, W p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p) :
    MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb m := by
  have e : rspOf m - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  obtain ⟨⟨hT, htop, hmap⟩, hinv, hla, hsc, hgs, hgo⟩ := h.rt
  rw [h.rsp] at hT htop hmap
  have hR8 : (rspOf m).toNat = c.R.toNat - 8 := by
    rw [hrsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
  have ha := h.align
  have hsr : ∀ p, scratchRet m c.S p → scratchRet m0 (c.S + 8) p := fun p hp ↦ by
    unfold scratchRet at hp ⊢
    rw [e] at hp; rw [h.rsp]
    exact inRange_mono (by omega) hp
  have hf := h.frame_of_fixed hk hs fun p hp ↦ c.frame_or_name (hW p hp).1
  have hfr := h.agree_frame hs fun p hp ↦ c.frame_or_name (hW p hp).1
  have hH : Held c s m.dmem := h.held.of_agree hk fun p hp ↦ hs p fun hw ↦ (hW p hw).2 hp
  obtain ⟨hc, hv, hvo, hco⟩ := h.consts
  have hm0r : (rspOf m0).toNat = c.R.toNat := by rw [h.rsp]
  refine ⟨⟨⟨by omega, by omega, fun i hi ↦ hk _ (by rw [e]; exact hmap i (by omega))⟩, hf.2.1, hf.2.2.1, fun p hp ↦ hsc p (hsr p hp),
      hf.2.2.2.2.2.1, fun l hl i hi hp ↦ hgo l hl i hi (hsr _ hp)⟩, hdf, by omega, hH.memHeld,
    Hints.HintsConsts.of_agree hc (fun p hp ↦ by
      rcases hp with ⟨l, hl, hp⟩ | hp | hp
      · exact hfr _ _ (fun r hr ↦ (h.held.consts r hr).1 l hl) (hc.1 l hl).2.2.1 p hp
      · exact hfr _ _ (fun r hr ↦ (h.held.consts r hr).2.1) hc.2.2.1 p hp
      · exact hfr _ _ (fun r hr ↦ (h.held.consts r hr).2.2) hc.2.1.2.1.2.1 p hp)
      (by rw [hm0r]; exact hT) (by omega) (by omega) (by omega),
    ⟨⟨hv.1.of_agree fun i hi ↦ hfr _ _ (fun r hr ↦ h.held.vtable r hr) hv.2 _ (inRange_off0 hi),
      hv.2⟩, hvo.of_stack (by rw [hm0r]; exact hT) (by omega) (by omega) (by omega)⟩, hco, ⟨?_, ?_⟩,
    fun r hr ↦ h.held.constsTable r (by
      rw [List.mem_singleton.mp hr]; simp [constRegs]), ?_, ?_⟩
  · have ht := h.tableOff.1
    unfold Hints.TableOffStack Apart at ht ⊢
    rw [e]; rw [h.rsp] at ht
    omega
  · intro hb hhb b hbm
    have ht := h.tableOff.2 hb hhb b hbm
    unfold Apart at ht ⊢
    rw [e]; rw [h.rsp] at ht
    omega
  · intro r hr
    rw [e]
    exact h.held.stack.1 r (by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_right _ (by simp [Ctx.fixedRegs])
      · exact List.mem_append_left _ (LS.mem_blocks.1 hr))
  · intro h0; rw [e]; exact h.held.stack.2.1 h0


end

end

end ProverX64V3Clmul.Execute.WalkMem
