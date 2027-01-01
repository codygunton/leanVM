module

public import ProverAsm.Witness.X64.BlockLanes.Kit
public import ProverAsm.Witness.X64.BlockLanes.Post
public import ProverAsm.Witness.X64.BlockLanes.Pieces
public import ProverAsm.Witness.X64.Tramp.Round.Spec
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# `block_lanes_into`'s body: what each cut carries

The facts at each cut (`P10` … `P626`), from the entry's to the epilogue's:

- `P10`: the frame's ghosts (`BaseG`), the runtime as at the entry (`c10`, `c19`);
- `P36`, `P39`: after `malloc`, the buffer (ghost `22`, `8 · len` bytes) handed out or not, the
  quotient `24 / depth` (ghost `25`);
- `P49`, `P56`: after the two `calloc`s, the state (`23`) and `u` (`24`), zeros;
- `PB`: from the slice on, the three blocks live (`Live`), the buffer's length in words (`27`);
- `StU`: the state and `u` after `r` rounds, as the model's `states`; `SegDone` the segments
  committed into the buffer; `rnd` the round (ghost `39`);
- `P460`, `P590`, `P617`: a round's start, its end (ghosts `40`, `41` the round's quotient and
  remainder by `depth`), after its `lanes` call; `P618`, `P624`, `P626`: the frees.

-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Model.KeccakGkr.Witness (states)
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add)
open ProverAsm.Statement.Commit (UsizeAt)

@[expose] public section

/-- The heap part: the slot's bytes. The buffer, the state and `u` are the runtime's memory at the entry
or were not data memory, which the frame allows. -/
abbrev Hs (x : Ctx) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a ↦ x.InSlot a

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (x : Ctx) : Nat → BitVec 64 := entryG x.m0 48 (gotLabs syms)

/-- The round (ghost `39`). -/
def rnd (g : Nat → BitVec 64) : Nat := (g 39).toNat

section
variable [Host]

/-! ## The facts -/

/-- At `c10` and `c19`: the frame's ghosts, the runtime as at the entry. -/
def P10 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ RtNow x [] d.dmem ∧ d.df = false

/-- What holds from `malloc`'s return on: the frame's ghosts, the quotient `24 / depth`. -/
def PQ (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ g 25 = BitVec.ofNat 64 x.q ∧ d.df = false

/-- After `malloc` (`c36`): the buffer handed out, `8`-aligned, or the allocation failed. -/
def P36 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PQ x g d ∧ ((g 22 = 0 ∧ RtNow x [] d.dmem ∧ Host.refuses) ∨
    (g 22 ≠ 0 ∧ (g 22).toNat % 8 = 0 ∧ RtNow x [(g 22, 8 * x.len)] d.dmem))

/-- The buffer allocated: not null, `8`-aligned. -/
def PBuf (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PQ x g d ∧ g 22 ≠ 0 ∧ (g 22).toNat % 8 = 0

/-- At `.LBB207_5` (`c39`): the buffer live. -/
def P39 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBuf x g d ∧ RtNow x [(g 22, 8 * x.len)] d.dmem

/-- After the first `calloc` (`c49`): the state zeros, or the allocation failed. -/
def P49 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBuf x g d ∧ ((g 23 = 0 ∧ RtNow x [(g 22, 8 * x.len)] d.dmem ∧ Host.refuses) ∨
    (g 23 ≠ 0 ∧ RtNow x [(g 23, stateBytes), (g 22, 8 * x.len)] d.dmem ∧
      BytesAt d.dmem (g 23) (List.replicate stateBytes 0)))

/-- After the second `calloc` (`c56`): the state zeros; `u` zeros, or the allocation failed. -/
def P56 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBuf x g d ∧ g 23 ≠ 0 ∧ BytesAt d.dmem (g 23) (List.replicate stateBytes 0) ∧
    ((g 24 = 0 ∧ RtNow x [(g 23, stateBytes), (g 22, 8 * x.len)] d.dmem ∧ Host.refuses) ∨
      (g 24 ≠ 0 ∧ RtNow x [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] d.dmem ∧
        BytesAt d.dmem (g 24) (List.replicate stateBytes 0)))

/-- The function's three live blocks: `u`, the state and the buffer. -/
abbrev Live (x : Ctx) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  RtNow x [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] d

/-- From the slice on: the buffer, the state and `u` live, the buffer's length in words. -/
def PB (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBuf x g d ∧ g 23 ≠ 0 ∧ g 24 ≠ 0 ∧ g 27 = BitVec.ofNat 64 x.len ∧ Live x g d.dmem

/-- **The state and `u` after `r` rounds**, as the model's. -/
def StU (g : Nat → BitVec 64) (r : Nat) (d : DataMem) : Prop :=
  BufIs d (g 23) 12800 (states #[] r).1 ∧ BufIs d (g 24) 12800 (states #[] r).2

/-- Before and after the slice (`c62`, `c372`): the state and `u` zeros. -/
def P62 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ StU g 0 d.dmem

/-- After the slot's round `0`, if there is a slot (`c420`): the state's words stored. -/
def P420 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P62 x g d ∧ SlotDone x 1 d.dmem

/-- **The slot's round `r`** in the frame's words: `D r + 63`, `u - D r`, and what the latch adds to them. -/
def SlotG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 42 = 63#64 + x.D (rnd g) ∧ g 43 = g 24 - x.D (rnd g) ∧ g 44 = x.stride * 8#64 ∧
    g 45 = -(x.stride * 8#64)

/-- After the first `lanes` call (`c429`): segment `0` committed. -/
def P429 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ StU g 0 d.dmem ∧ SegDone x (g 22) 1 d.dmem ∧ SlotDone x 1 d.dmem

/-- The rounds' facts: the round `r` between `1` and the last, the state and `u` after `n` rounds,
the segments `mm < M` committed, the slot's rounds `r < R` stored. -/
def PL (x : Ctx) (g : Nat → BitVec 64) (n M R : Nat) (d : MachineData) : Prop :=
  PB x g d ∧ 1 ≤ rnd g ∧ rnd g ≤ x.last ∧ StU g n d.dmem ∧ SegDone x (g 22) M d.dmem ∧
    SlotDone x R d.dmem ∧ SlotG x g

/-- At a round's start (`c460`): `r − 1` rounds done, the segments of the rounds before `r`. -/
def P460 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL x g (rnd g - 1) ((rnd g - 1) / x.depth + 1) (rnd g) d

/-- At a round's end (`c590`): round `r` done, its quotient and remainder by `depth`. -/
def P590 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL x g (rnd g) ((rnd g - 1) / x.depth + 1) (rnd g + 1) d ∧
    g 40 = BitVec.ofNat 64 (rnd g / x.depth) ∧ g 41 = BitVec.ofNat 64 (rnd g % x.depth)

/-- After a round's `lanes` call (`c617`) and at the loop's latch (`c452`): the segments up to
round `r`'s. -/
def P617 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL x g (rnd g) (min (rnd g / x.depth + 1) x.q) (rnd g + 1) d

/-- At the frees (`c618`): every segment committed. -/
def P618 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ SegDone x (g 22) x.q d.dmem ∧ SlotDone x 25 d.dmem

/-- After the first `free` (`c624`): the state and the buffer live. -/
def P624 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBuf x g d ∧ g 23 ≠ 0 ∧ g 27 = BitVec.ofNat 64 x.len ∧
    RtNow x [(g 23, stateBytes), (g 22, 8 * x.len)] d.dmem ∧ SegDone x (g 22) x.q d.dmem ∧
    SlotDone x 25 d.dmem

/-- After the second `free` (`c626`): the buffer the only live block. -/
def P626 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBuf x g d ∧ g 27 = BitVec.ofNat 64 x.len ∧ RtNow x [(g 22, 8 * x.len)] d.dmem ∧
    SegDone x (g 22) x.q d.dmem ∧ SlotDone x 25 d.dmem

end

/-! ## Ghosts that no fact of a cut reads -/

/-- A value of ghosts outside `J`, literals, labels and region pointers, by operations: it reads
no register and no memory. -/
def avoids (J : List Nat) : Sym → Bool
  | .var j => !J.contains j
  | .lit _ | .ptr _ _ | .label _ => true
  | .bin _ _ a b => avoids J a && avoids J b
  | .un _ _ a => avoids J a
  | _ => false

/-- **A value that reads no ghost of `J`** is the same at two cuts of the same regions under ghosts
that differ only in `J`, whatever the machine. -/
theorem eval_avoids2 [Kraken.Labels] [Host] {A B : Cut2} {k : Nat} {g g' : Nat → BitVec 64}
    {J : List Nat} (hr : B.regions g' = A.regions g) (hv : ∀ j, j ∉ J → g' j = g j)
    {d d' : MachineData} : ∀ v : Sym, avoids J v = true →
      v.eval (B.envAt k g' d') = v.eval (A.envAt k g d)
  | .var j, h => hv j (by simpa [avoids] using h)
  | .lit _, _ | .label _, _ => rfl
  | .ptr r o, _ => by
    simp only [Sym.eval, Env.base, Cut.envAt, Cut.env, Env.ofMachine, hr]
  | .bin _ _ a b, h => by
    simp only [avoids, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_avoids2 (d := d) (d' := d') hr hv a h.1,
      eval_avoids2 (d := d) (d' := d') hr hv b h.2]
  | .un _ _ a, h => by
    simp only [avoids] at h
    simp only [Sym.eval, eval_avoids2 (d := d) (d' := d') hr hv a h]
  | .reg _, h | .load _ _ _, h | .retAddr, h | .vreg _ _, h | .loadx _ _ _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [avoids] at h

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- **Other ghosts at a cut**: ghosts `J` that none of its regions, registers, words and bounds
reads, and no fixed one, may take any values. -/
theorem At2.reghost (hA : At2 k m0 fsz Out H A P g st rel) {J : List Nat}
    (hv : ∀ j, j ∉ J → g' j = g j) (hJ : ∀ j ∈ J, 18 ≤ j) (hrsJ : A.rs.all (!J.contains ·.1))
    (hregs : ∀ p ∈ A.regs, A.S.reg p.1 = some p.2 ∧ avoids J p.2 = true) (hwords : A.words.all (avoids J ·.v))
    (hbds : A.bounds.all (avoids J ·.1)) (hal : A.aliases = []) (hvr : A.vregs = [])
    (hl : ∀ p ∈ A.labels, A.labels.lookup p.1 = some p.2) (hH : ∀ a, H g a → H' g' a)
    (hP : P' g' st.data) : At2 k m0 fsz Out H' A P' g' st rel := by
  have hg : ∀ q ∈ A.rs, g' q.1 = g q.1 := fun q hq ↦ hv _ (by
    have := List.all_eq_true.mp hrsJ q hq
    simpa using this)
  have hr : A.regions g' = A.regions g := regions_same rfl hg
  have he := eval_avoids2 (A := A) (B := A) (k := k) (d := st.data) (d' := st.data) hr hv
  refine hA.ofPieceG (B := A) hA.pc rfl rfl rfl hg
    (fun j hj ↦ hv j fun h ↦ absurd (hJ j h) (by omega)) (fun _ h ↦ h) hH (Kept.refl _)
    (W := fun _ ↦ False) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim) (fun p hp ↦ ?_)
    (fun w hw ↦ ⟨hw, he _ (List.all_eq_true.mp hwords w hw), fun _ _ h ↦ h⟩) hl
    (fun q hq ↦ by rw [hal] at hq; cases hq) (fun q hq ↦ ?_) hvr hP
  · rw [he _ (hregs p hp).2]
    exact hA.m.regs p.1 p.2 (hregs p hp).1
  · rw [he _ (List.all_eq_true.mp hbds q hq)]
    exact hA.m.bounds q.1 q.2 hq

end

/-- `BaseG` reads only the ghosts `17`, `5`, `3` and `18` to `21`. -/
theorem BaseG.congr [Host] {x : Ctx} {g g' : Nat → BitVec 64} (h : BaseG x g)
    (hv : ∀ j ∈ [17, 5, 3, 18, 19, 20, 21], g' j = g j) : BaseG x g' := by
  obtain ⟨h17, h5, h3, h18, h19, h20, h21⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨e17, e5, e3, e18, e19, e20, e21⟩ := hv
  exact ⟨e17.trans h17, e5.trans h5, e3.trans h3, e18.trans h18, e19.trans h19, e20.trans h20,
    e21.trans h21⟩

/-- Bytes kept by a change of memory elsewhere. -/
theorem bytesAt_keep {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hn : ∀ i < bs.length, ¬ W (a + BitVec.ofNat 64 i)) : BytesAt d' a bs := fun i hi ↦ by
  rw [hs _ (hn i hi)]; exact h i hi

/-! ## Addresses -/

theorem syms_mem {l : Label} (hl : l ∈ syms) : l ∈ runtimeSyms := by
  simp only [syms, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> decide

/-- Two byte ranges apart, as bytes. -/
theorem ne_of_apart {a b : BitVec 64} {n m i j : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hi : i < n) (hj : j < m) : a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  intro e
  have := congrArg BitVec.toNat e
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- A `usize`, as a word. -/
theorem wordAt_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : WordAt d a 8 n := by
  obtain ⟨hlt, hb⟩ := h
  refine ProverAsm.Runtime.wordAt_of_digits (by omega) fun i hi ↦ ?_
  have hl : i < (LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64).length := by
    simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [hb i hl]
  have e := (List.getElem?_eq_getElem hl).symm.trans (Tramp.Round.wordBytes_getElem? _ hi)
  rw [e, ProverAsm.Witness.X64.Tramp.Run.byteOf_eq]
  congr 2
  exact congrArg (· / 256 ^ i) (Nat.mod_eq_of_lt hlt)

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The result and the slot**: not wrapping, off the stack, none of the runtime's, apart from
the GOT slots. -/
theorem Ok.argOff (hx : Ok x) {a : BitVec 64} (ha : (a, 24) ∈ [(x.res, 24), (x.slot, 24)]) :
    NoWrap a 24 ∧ ∀ i < 24, ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 i) ∧
      ¬ x.σ0.own (a + BitVec.ofNat 64 i) ∧
      ∀ l ∈ runtimeSyms, ∀ j < 8, a + BitVec.ofNat 64 i ≠ gotAddr l + BitVec.ofNat 64 j := by
  obtain ⟨⟨hnw, hap⟩, hown, hgot⟩ := hx.regions.1 _ (List.mem_append_left _ ha)
  have hst := hx.stack
  unfold StackOk at hst
  have hsnw : NoWrap (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S + 8) := by
    unfold NoWrap
    rw [Tramp.Round.toNat_sub_ofNat hst.1]
    omega
  refine ⟨hnw, fun i hi ↦ ⟨Tramp.Round.not_inRange_apart (Or.symm hap) hsnw hnw hi, hown i hi,
    fun l hl j hj e ↦ hgot l hl j hj (e ▸ inRange_add hi)⟩⟩

omit [Host] in
theorem res_mem : (x.res, 24) ∈ [(x.res, 24), (x.slot, 24)] := List.mem_cons_self
omit [Host] in
theorem slot_mem : (x.slot, 24) ∈ [(x.res, 24), (x.slot, 24)] :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- The result and the slot are apart. -/
theorem Ok.resSlot (hx : Ok x) : Apart x.res 24 x.slot 24 := (List.pairwise_pair
    (R := fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2)).mp
  (List.pairwise_append.mp hx.regions.2).1

/-- **A byte of the slot's extent**: data memory at the entry, off the stack, none of the runtime's, apart from
the GOT slots, the result and the slot's own words. -/
theorem Ok.slotOff (hx : Ok x) {p : BitVec 64} (h : x.InSlot p) :
    ¬ scratchRet x.m0 x.S p ∧ (¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧
      OffRt x.σ0 0 (fun _ ↦ 0) 0 (fun _ ↦ (0, 0)) p) ∧
      ¬ InRange x.res 24 p ∧ ¬ InRange x.slot 24 p := by
  obtain ⟨b, hb, hin⟩ := h
  have hm : (b, 2560000) ∈ ProverAsm.Contract.KeccakGkr.slotRegions x.sl := by
    simp [ProverAsm.Contract.KeccakGkr.slotRegions, hb]
  have hsa := hx.slotAt
  rw [hb] at hsa
  obtain ⟨⟨hnw, hap⟩, hown, hgot⟩ := hx.regions.1 _ (List.mem_append_right _ hm)
  have hpw := (List.pairwise_append.mp hx.regions.2).2.2
  obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hin
  have hst := hx.stack
  unfold StackOk at hst
  have hsnw : NoWrap (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S + 8) := by
    unfold NoWrap
    rw [Tramp.Round.toNat_sub_ofNat hst.1]
    omega
  refine ⟨Tramp.Round.not_inRange_apart (Or.symm hap) hsnw hnw hj, ⟨hown j hj, fun hu ↦ ?_, hown j hj,
    fun l hl i hi hg ↦ hgot l hl i hi (Tramp.inRange_one.mp hg ▸ inRange_add hj),
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩,
    Tramp.Round.not_inRange_apart (hpw _ res_mem _ hm) (hx.argOff res_mem).1 hnw hj,
    Tramp.Round.not_inRange_apart (hpw _ slot_mem _ hm) (hx.argOff slot_mem).1 hnw hj⟩
  have := hsa.2.2.2 j hj
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- With a slot at `b`: the base `b`, the stride `12800`, and round `r` at `b` plus `102400 r`. -/
theorem Ok.slotSome (hx : Ok x) {b : BitVec 64} (hb : x.sl = some b) :
    x.tag = true ∧ x.last = 24 ∧ x.base = b ∧ x.stride = 12800#64 ∧
      ∀ r, x.D r = b + BitVec.ofNat 64 (102400 * r) := by
  have hsa := hx.slotAt
  rw [hb] at hsa
  have w : ∀ {a : BitVec 64} {n : Nat}, UsizeAt x.m0.dmem a n → wordOf x.m0.dmem a 8 = n :=
    fun h ↦ (wordAt_of_usizeAt h).2
  have ht : x.tag = true := by simp [Ctx.tag, hb]
  have e1 : x.base = b := by
    unfold Ctx.base
    rw [show wordOf x.m0.dmem (x.slot + BitVec.ofNat 64 8) 8 = b.toNat from w hsa.2.1,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e2 : x.stride = 12800#64 := by
    unfold Ctx.stride
    rw [show wordOf x.m0.dmem (x.slot + BitVec.ofNat 64 16) 8 = 12800 from w hsa.2.2.1]
  refine ⟨ht, by simp [Ctx.last, ht], e1, e2, fun r ↦ ?_⟩
  unfold Ctx.D
  rw [e1, e2, BitVec.mul_assoc, show 12800#64 * 8#64 = BitVec.ofNat 64 102400 from rfl,
    ← BitVec.ofNat_mul, Nat.mul_comm r]

/-- A byte of the outer stack lies below the frame's region. -/
theorem Ok.outLow_lt (hx : Ok x) {p : BitVec 64} (h : InRange x.lo (x.fr - 8#64 - x.lo).toNat p) :
    p.toNat < x.fr.toNat - 8 := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  simp only [InRange] at h
  rw [e, BitVec.toNat_sub] at h
  have := p.isLt
  omega

/-- A GOT slot's byte: data memory, none of the runtime's, off the stack, not the outer memory. -/
theorem Ok.gotByte (hx : Ok x) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    (x.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome ∧
      ¬ x.σ0.own (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ scratchRet x.m0 x.S (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ x.Out (gotAddr l + BitVec.ofNat 64 i) := by
  have hg := hx.rtAt.2.2.1 l hl
  have hns : ¬ scratchRet x.m0 x.S (gotAddr l + BitVec.ofNat 64 i) := fun h ↦
    hx.gotOffStack hl hi h rfl
  exact ⟨hg.1.1 i hi, hg.2.2 i hi, hns, fun ho ↦ ho.elim (fun h ↦ hns (hx.outLow h))
    (hg.2.2 i hi)⟩

/-- A byte of the result or the slot: not the outer memory. -/
theorem Ok.argOut (hx : Ok x) {a : BitVec 64} (ha : (a, 24) ∈ [(x.res, 24), (x.slot, 24)])
    {i : Nat} (hi : i < 24) : ¬ x.Out (a + BitVec.ofNat 64 i) := fun ho ↦
  ho.elim (fun h ↦ ((hx.argOff ha).2 i hi).1 (hx.outLow h)) ((hx.argOff ha).2 i hi).2.1

/-- A byte of the pushes' region: not the outer memory. -/
theorem Ok.pushOut (hx : Ok x) {i : Nat} (hi : i < 56) :
    ¬ x.Out (x.rsp0 - 48#64 + BitVec.ofNat 64 i) := by
  have hs := hx.pushByte hi
  refine fun ho ↦ ho.elim (fun h ↦ ?_) (hx.stackOff hs).1
  have hlt := hx.outLow_lt h
  have hfr := hx.fr_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have : (x.rsp0 - 48#64 + BitVec.ofNat 64 i).toNat = x.rsp0.toNat - 48 + i := by
    simp only [Ctx.rsp0] at *; bv_omega
  omega


/-! ## Memory at a cut -/

section
variable {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- The dirty ranges of the cuts from directive `10` on. -/
abbrev DirtyOk (c : Cut2) : Prop := ∀ q ∈ c.dirty, q ∈ [(0, 0, 48), (6, 0, 1256)]

/-- **The dirty ranges of a cut from directive `10` on are on the stack.** -/
theorem Ok.dirtyStack (hx : Ok x) (hrs : c.rs = rs) (hd : DirtyOk c) (hB : BaseG x g)
    {d : MachineData} {a : BitVec 64} (h : InLim (c.envAt k g d) c.dirty a) :
    scratchRet x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have := hd q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := region0 hrs hb
    rw [hB.1] at h1 h2
    exact hx.pushIn (lo := 0) (hi := 48) (by decide) h1 h2
  · obtain ⟨rfl, rfl⟩ := region6 hrs hb
    exact hx.frameIn hB.2.2.2.2.2.2 (lo := 0) (hi := 1256) (by decide) h1 h2

/-- **A byte off the stack and the runtime's memory at the entry, data memory then**, is as at the
entry at a cut from directive `10` on. -/
theorem Ok.sameAt (hx : Ok x) (hA : At2 k x.m0 48 x.Out (Hs x) c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs)
    (hd : DirtyOk c) (hB : BaseG x g) {p : BitVec 64} (h1 : ¬ scratchRet x.m0 x.S p)
    (h2 : ¬ x.σ0.own p) (h3 : (x.m0.dmem.get? p).isSome) (h4 : ¬ x.InSlot p) :
    st.data.dmem.get? p = x.m0.dmem.get? p :=
  hA.frame p fun h ↦ by
    rcases h with h | h | h | h
    · exact h1 (hx.dirtyStack hrs hd hB h)
    · exact h4 h
    · rcases h with h | h
      · exact h1 (hx.outLow h)
      · exact h2 h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h3; cases h3

/-- A table's byte: data memory at the entry, none of the runtime's, off the stack. -/
theorem Ok.tabByte (hx : Ok x) {t : Label × List UInt8} (ht : t ∈ tabs) {i : Nat}
    (hi : i < t.2.length) :
    (x.m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)).isSome ∧
      ¬ x.σ0.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) ∧
      ¬ scratchRet x.m0 x.S ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨-, hmap, hnw, hap⟩ := hx.tables t ht
  have hst := hx.stack
  unfold StackOk at hst
  have hsnw : NoWrap (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S + 8) := by
    unfold NoWrap
    rw [Tramp.Round.toNat_sub_ofNat hst.1]
    omega
  exact ⟨hmap i hi, hx.tabOwn t ht i hi,
    Tramp.Round.not_inRange_apart (Or.symm hap) hsnw hnw hi⟩

/-- **A table at a cut from directive `10` on**: its bytes as at the entry, missing the writes
`W` on the stack, in the runtime's memory at the entry, where there was no data memory or in the slot. -/
theorem Ok.tableOffS (hx : Ok x) (hA : At2 k x.m0 48 x.Out (Hs x) c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs)
    (hd : DirtyOk c) (hB : BaseG x g) {t : Label × List UInt8} (ht : t ∈ tabs) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → scratchRet x.m0 x.S p ∨ x.σ0.own p ∨ Unm x.m0 p ∨ x.InSlot p) :
    Tramp.TableOff st.data.dmem t W := by
  obtain ⟨⟨hby, hal⟩, -, hnw, -⟩ := hx.tables t ht
  refine ⟨fun i hi ↦ ?_, hnw, hal, fun i hi hw ↦ ?_⟩
  · obtain ⟨h3, h2, h1⟩ := hx.tabByte ht hi
    rw [hx.sameAt hA hrs hd hB h1 h2 h3 (hx.tabSlot t ht i hi)]
    exact hby i hi
  · obtain ⟨h3, h2, h1⟩ := hx.tabByte ht hi
    rcases hW _ hw with h | h | h | h
    · exact h1 h
    · exact h2 h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h3; cases h3
    · exact hx.tabSlot t ht i hi h

/-- `Ok.tableOffS` for writes off the slot. -/
theorem Ok.tableOff (hx : Ok x) (hA : At2 k x.m0 48 x.Out (Hs x) c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs)
    (hd : DirtyOk c) (hB : BaseG x g) {t : Label × List UInt8} (ht : t ∈ tabs) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → scratchRet x.m0 x.S p ∨ x.σ0.own p ∨ Unm x.m0 p) :
    Tramp.TableOff st.data.dmem t W :=
  hx.tableOffS hA hrs hd hB ht fun p hp ↦ (hW p hp).imp_right (Or.imp_right .inl)

/-- A byte of a cut's region from directive `10` on is none of the slot's extent. -/
theorem Ok.regionNotSlot (hx : Ok x) (hrs : c.rs = rs) (hB : BaseG x g) {r : Nat} {b : BitVec 64}
    {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ x.InSlot (b + BitVec.ofNat 64 i) := by
  intro h
  obtain ⟨hs, ⟨-, -, -, hgot, -⟩, hres, hslot⟩ := hx.slotOff h
  obtain ⟨h17, h5, h3, h18, h19, h20, h21⟩ := hB
  rcases regions_rs hrs hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [h17] at hs; exact hs (hx.pushByte hi)
  · rw [h5] at hres; exact hres (inRange_add hi)
  · rw [h3] at hslot; exact hslot (inRange_add hi)
  · rw [h18] at hgot; exact hgot _ malloc_mem i hi (Tramp.inRange_one.mpr rfl)
  · rw [h19] at hgot; exact hgot _ calloc_mem i hi (Tramp.inRange_one.mpr rfl)
  · rw [h20] at hgot; exact hgot _ free_mem i hi (Tramp.inRange_one.mpr rfl)
  · rw [h21] at hs; exact hs (hx.frameByte hi).2.1

/-- **A cut's words miss a write** in the outer memory, where there was no data memory, in the slot's extent,
or in the ranges `L` of the frame's region, which the words avoid. -/
theorem Ok.wordsMiss (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs)
    (hborn : c.born = []) (hro : 6 ∉ c.ro) (hB : BaseG x g) {W : BitVec 64 → Prop}
    {L : List (Nat × Nat)} (hL : ∀ q ∈ L, q.1 < q.2 ∧ q.2 ≤ 1256)
    (hW : ∀ p, W p → x.Out p ∨ Unm x.m0 p ∨ x.InSlot p ∨
      ∃ q ∈ L, InRange (g 21 + BitVec.ofNat 64 q.1) (q.2 - q.1) p)
    {w : Write} (hfit : w.off + w.n ≤ sizeAt c.toCut w.r)
    (h6 : w.r = 6 → ∀ q ∈ L, w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) :
    ∀ i < w.n, ¬ W ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) := by
  intro i hi' hw
  obtain ⟨b, sz, hb, hsz⟩ := regions_of_sizeAt (A := c.toCut) (g := g) hfit (by omega)
  have hb' : (c.envAt k g st.data).regions[w.r]? = some (b, sz) := hb
  rw [Env.base_eq (env := c.envAt k g st.data) hb'] at hw
  have hj : w.off + i < sz := by omega
  have hb6 : (c.envAt k g st.data).regions[6]? = some (g 21, 1256) := by
    show (c.regions g)[6]? = _
    rw [Cut.regions_get, hrs]; rfl
  have nw6 := hA.wf.noWrap 6 _ _ hb6
  have nwr := hA.wf.noWrap w.r _ _ hb'
  rcases hW _ hw with h | h | h | ⟨q, hq, h⟩
  · exact hA.outer w.r b sz hb (by rw [hborn]; exact List.not_mem_nil) _ hj h
  · unfold Unm at h
    have := hx.regionMapped hrs hB hb hj
    rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · exact hx.regionNotSlot hrs hB hb hj h
  · obtain ⟨hq1, hq2⟩ := hL q hq
    unfold InRange at h
    have e2 := toNat_add_ofNat (g 21) q.1 (by omega)
    by_cases hr : w.r = 6
    · rw [hr, hb6] at hb'
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have e1 := toNat_add_ofNat (g 21) (w.off + i) (by omega)
      rw [BitVec.toNat_sub, e1, e2] at h
      rcases h6 hr q hq with h' | h' <;> omega
    · have hd := hA.wf.disjointOf 6 w.r _ _ _ _ hro (Ne.symm hr) hb6 hb'
      have e1 := toNat_add_ofNat b (w.off + i) (by omega)
      rw [BitVec.toNat_sub, e1, e2] at h
      have := (b + BitVec.ofNat 64 (w.off + i)).isLt
      omega

/-- **The slot's words' ghosts** at a cut from directive `10` on: the base and the stride. -/
theorem Ok.slotGhosts (hx : Ok x) {t : Bool} (hA : At2 k x.m0 48 x.Out (Hs x) c P g st (rtRel x.σ0.own))
    (hrs : c.rs = rs) (hd : DirtyOk c) (hB : BaseG x g) (hw : ∀ w ∈ fixedWords t, w ∈ c.words) :
    g 28 = x.base ∧ g 29 = x.stride := by
  have word : ∀ {o j : Nat}, o + 8 ≤ 24 → (⟨2, o, 8, .var j⟩ : Write) ∈ fixedWords t →
      g j = BitVec.ofNat 64 (wordOf x.m0.dmem (x.slot + BitVec.ofNat 64 o) 8) := fun {o j} ho hm ↦ by
    have h := (Tramp.Run.wordAt_of_known (d := st.data.dmem) fun i hi ↦ hA.m.known _ (hw _ hm) i hi).2
    simp only at h
    rw [(base_rs hrs).2.2.1, hB.2.2.1] at h
    have e : wordOf st.data.dmem (x.slot + BitVec.ofNat 64 o) 8 =
        wordOf x.m0.dmem (x.slot + BitVec.ofNat 64 o) 8 := ProverAsm.Runtime.wordOf_congr fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha := (hx.argOff slot_mem).2 (o + i) (by omega)
      exact hx.sameAt hA hrs hd hB ha.1 ha.2.1 (hx.slotMapped _ (by omega)) fun h' ↦
        (hx.slotOff h').2.2.2 (inRange_add (by omega))
    rw [← e, h]
    show g j = BitVec.ofNat 64 (g j).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨word (o := 8) (j := 28) (by decide) (by simp [fixedWords]),
    word (o := 16) (j := 29) (by decide) (by simp [fixedWords])⟩

/-- RSP at a cut from directive `10` on: the frame. -/
theorem rsp_cut (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs)
    (hr : c.S.reg .rsp = some (.ptr 6 8)) (h21 : g 21 = x.fr - 8#64) : rspOf st.data = x.fr := by
  rw [show rspOf st.data = _ from hA.m.regs .rsp _ hr]
  show (c.envAt k g st.data).base 6 + BitVec.ofInt 64 8 = _
  rw [(base_rs hrs).2.2.2.2.2.2, h21, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- A frame word a cut knows, at frame offset `o`. -/
theorem frameWord_of (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs)
    (hrsp : rspOf st.data = x.fr) (h21 : g 21 = x.fr - 8#64) {o : Nat} {v : Sym}
    (hw : fw o v ∈ c.words) :
    Tramp.frameWord st.data o = (v.eval (c.envAt k g st.data)).toNat := by
  have h := (Tramp.Run.wordAt_of_known (d := st.data.dmem) fun i hi ↦ hA.m.known _ hw i hi).2
  unfold Tramp.frameWord
  rw [hrsp]
  simp only [fw] at h
  rw [(base_rs hrs).2.2.2.2.2.2, h21] at h
  rw [← h]
  congr 1
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

/-- The frame's bytes: on the stack. -/
theorem Ok.frS (hx : Ok x) {i : Nat} (hi : i < 1248) :
    scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := by
  have e : x.fr + BitVec.ofNat 64 i = x.fr - 8#64 + BitVec.ofNat 64 (8 + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [e]
  exact (hx.frameByte (by omega)).2.1

end

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
