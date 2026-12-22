module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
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
`None` (`1384`), `2^60 - 1` (`2088`), the product's reduction constant `27` and the `0` above it
(`128`, `136`). -/
def loopWords : List Write :=
  [⟨0, 16, 8, .ptr 2 0⟩, ⟨0, 32, 8, .ptr 1 0⟩, ⟨0, 712, 8, .ptr 2 48⟩, ⟨0, 1232, 8, .ptr 2 24⟩,
    ⟨0, 1368, 8, .ptr 2 72⟩, ⟨0, 992, 8, .ptr 3 0⟩, ⟨0, 2104, 8, .ptr 3 48⟩,
    ⟨0, 1432, 8, .ptr 4 0⟩, ⟨0, 1392, 8, .lit (2 ^ 64 - 1)⟩, ⟨0, 2096, 8, .lit (2 ^ 60 - 1)⟩,
    ⟨0, 136, 8, .lit 27⟩, ⟨0, 144, 8, .lit 0⟩]

/-- The fixed regions' sizes. -/
def fixedSizes : List Nat := [frameBytes, walkResBytes, memBytes, runBytes, 24]

/-- **A handler's symbolic state at its entry**: the fixed regions, then `ex` (sizes); RSP
`.ptr 0 8` and the registers `regs`; the words `loopWords` and `ws`; the aliases `al`; `ro` the
read-only regions. -/
def handlerS (ex : List Nat) (ro : List Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) : SState :=
  { initRo ro (fixedSizes ++ ex) ((.rsp, .ptr 0 8) :: regs) [] [] al with known := loopWords ++ ws }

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

/-- **The environment is well formed**, given the extra regions: data memory not wrapping around,
apart from the fixed regions, and apart from each other unless both are read-only (indices
`5 + j`). -/
theorem On.env_wf (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hex : ∀ e ∈ ex, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hfix : ∀ e ∈ ex, ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2)
    (hpair : ∀ j j' e e', j ≠ j' → (5 + j ∉ ro ∨ 5 + j' ∉ ro) → ex[j]? = some e →
      ex[j']? = some e' → Apart e.1 e.2 e'.1 e'.2) :
    (c.env m ex ro ret).WFRo := by
  have hlen : c.fixedRegs.length = 5 := rfl
  refine Env.wf_of_ro (allOf_forall fun e he ↦ ?_) fun r r' b b' n n' hro hne hb hb' ↦ ?_
  · change e ∈ c.fixedRegs ++ ex at he
    rcases List.mem_append.mp he with he | he
    · exact ⟨h.held.mapped e he, h.fixed_noWrap he⟩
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
theorem On.handler_match [Kraken.Labels] (h : On c s L m) {pc steps fp : Nat}
    (hit : IterLocals c pc steps fp m.dmem) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {regs : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)}
    (hregs : ∀ p ∈ regs, m.regs.get64 p.1 = p.2.eval (c.env m ex ro ret))
    (hws : ∀ w ∈ ws, ∀ i < w.n,
      m.dmem.get? ((c.env m ex ro ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.env m ex ro ret)) i))
    (hal : ∀ p ∈ al, p.1.eval (c.env m ex ro ret) =
      (c.env m ex ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) :
    Match (c.env m ex ro ret) (handlerS (ex.map (·.2)) ro regs ws al) m := by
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
  refine { match_ofMachine_ro (ro := ro) (sregions := fixedSizes ++ ex.map (·.2)) (labels := [])
      (bounds := []) ?_ hregs' trivial trivial (allOf_forall hal) with known := ?_ }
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
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
      · exact slot_byte hit.2.2.2.2.2.2.1 (by rw [Sym.eval, BitVec.toNat_ofNat]) hi
      · exact slot_byte hit.2.2.2.2.2.2.2 (by rw [Sym.eval, BitVec.toNat_ofNat]) hi
    · exact hws w hw i hi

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
  have hle : ∀ w ∈ slotOffs, w.1 + 8 + w.2 ≤ frameBytes ∧ 0 < w.2 := by decide
  rcases hp with ((⟨w, hw, h⟩ | h | h | h | h | h | h) | (h | h | h | h | h | h | h | h) |
    ⟨hl', h | h | h | h⟩)
  · exact ⟨(w.1 + 8, w.2), List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem hw))), hin (hle w hw).1 (hle w hw).2 h⟩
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
  refine ⟨hk, c.rt.inv_frame _ _ _ hinv fun p hp ↦ hs p fun hin ↦ h.held.notOwned p hin hp,
    ⟨hla.1, hla.2.1, fun b hb ↦ ?_⟩, fun p hp ↦ hs p fun hin ↦ hp (.inr ?_), fun p hp ↦ .inl hp,
    ⟨fun l hl ↦ ⟨(hgot.1 l hl).1.of_agree fun i hi ↦ hs _ fun ⟨r, hr, hp⟩ ↦
      h.held.got r hr l hl i hi hp, (hgot.1 l hl).2⟩, hgot.2⟩⟩
  · obtain ⟨hm, hnw, h0, hlt⟩ := hla.2.2 b hb
    exact ⟨fun i hi ↦ hk _ (hm i hi), hnw, h0, hlt⟩
  · rcases hsplit p hin with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)

end

end

end ProverX64V3Clmul.Execute.WalkMem
