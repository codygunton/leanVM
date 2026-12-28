module

public import ProverAsm.Witness.X64.Tramp.Fc.Block
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: from the slice to the round loop

The block's facts from the slice on (`PB`, `RoundSt`, `SlotDone`) and the steps that walk:

- `c653_step`: the task plus one into the frame (`c654`, round `0`'s copy's start);
- `c694_step`: the first call of the `lanes` closure (`c696`), which changes only its stack;
- `c696_step`: the round loop's frame words, on to its first round (`c725`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverAsm.Witness.X64.Lanes (FcLanesSpec FcLanesPre FcLanesPost fcLanesTables)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- Round `r` of slot `t`: block `t` of the extent's round `r`. -/
def slotRound (x : Ctx) (t r : Nat) : BitVec 64 :=
  x.ext + BitVec.ofNat 64 (8 * ((r * x.written + t) * 12800))

/-- The heap part from a block's rounds on: the extent's blocks of the claim's tasks up to the
current one. -/
def Hb (x : Ctx) (g : Nat → BitVec 64) : BitVec 64 → Prop := x.Exts x.start ((g 25).toNat + 1)

/-- **Slot `t`'s rounds below `r`** hold the model's words. -/
def SlotDone (x : Ctx) (t r : Nat) (d : DataMem) : Prop :=
  ∀ r' < r, ∀ k < 12800,
    WordAt d (x.ext + BitVec.ofNat 64 (8 * ((r' * x.written + t) * 12800 + k))) 8
      (fcVal x ((r' * x.written + t) * 12800 + k)).toNat

/-- After round `0`'s copy (`c694`) and the first `lanes` (`c696`). -/
def P694 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ RoundSt x g 0 d.dmem ∧ SlotDone x (g 25).toNat 1 d.dmem

/-- The round loop's ghosts at round `r = g 38`: the round's address plus `63` (`40`), `u` minus
it (`41`), plus and minus `8·stride` (`42`, `43`), `u + 32` (`44`), the state plus `32` (`45`). -/
def RoundG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  let r := (g 38).toNat
  1 ≤ r ∧ r ≤ 24 ∧ g 40 = 63#64 + slotRound x (g 25).toNat r ∧
    g 41 = g 34 - slotRound x (g 25).toNat r ∧ g 42 = g 36 * 8#64 ∧ g 43 = -(g 36 * 8#64) ∧
    g 44 = g 34 + 32#64 ∧ g 45 = 32#64 + g 33

/-- **A round's start** (`c725`), round `r = g 38`: the state and `u` after round `r - 1`, slot
`t`'s rounds below `r` done. -/
def P725 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ RoundG x g ∧ RoundSt x g ((g 38).toNat - 1) d.dmem ∧
    SlotDone x (g 25).toNat (g 38).toNat d.dmem

/-- Slot `t`'s base is its round `0`. -/
theorem slotBase_eq (x : Ctx) (t : Nat) : x.slotBase t = slotRound x t 0 := by
  unfold Ctx.slotBase slotRound
  congr 2
  rw [Nat.zero_mul, Nat.zero_add]; omega

/-- The next round of slot `t`: `8·stride` bytes on. -/
theorem slotRound_succ (x : Ctx) (t r : Nat) :
    slotRound x t r + BitVec.ofNat 64 (x.written * 12800) * 8#64 = slotRound x t (r + 1) := by
  unfold slotRound
  rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  rw [Nat.add_mul r 1 x.written, Nat.one_mul]
  omega

section
variable [Kraken.Labels]

/-- **The slot's done rounds stay** under a change of memory off the claim's blocks of the extent. -/
theorem SlotDone.frame {x : Ctx} (hx : Ok x) {g : Nat → BitVec 64} (ht : TaskG x g) {r : Nat} (hr : r ≤ 25) {d d' : DataMem}
    (h : SlotDone x (g 25).toNat r d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ x.Mine p) : SlotDone x (g 25).toNat r d' :=
  fun r' hr' k hk ↦ WordAt.of_sameOutside (h r' hr' k hk) hs fun j hj _ hw ↦
    hW _ hw (hx.extWord_exts ht.1 ht.2.1 (Nat.lt_of_lt_of_le ht.2.1 hx.inside) (by omega) hk hj)

omit [Kraken.Labels] in
/-- The state and `u` stay under a change of memory off them. -/
theorem RoundSt.frame {x : Ctx} {g : Nat → BitVec 64} {r : Nat} {d d' : DataMem}
    (h : RoundSt x g r d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (h33 : ∀ p, W p → ¬ InRange (g 33) 102400 p) (h34 : ∀ p, W p → ¬ InRange (g 34) 102400 p) :
    RoundSt x g r d' := by
  have key : ∀ (a : BitVec 64), (∀ p, W p → ¬ InRange a 102400 p) → ∀ {f}, BufIs d a 12800 f →
      BufIs d' a 12800 f := fun a ha f hf j hj ↦ (hf j hj).of_sameOutside hs fun i hi _ hw ↦
    ha _ hw (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Run.inRange_add (by omega))
  exact ⟨key _ h33 h.1, key _ h34 h.2⟩

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A block task's facts survive writes on the claim's stack.** -/
theorem PB.frame (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} (h : PB x g d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.S p) (hdf : d'.df = false) : PB x g d' := by
  obtain ⟨⟨hb, ht, hext, -, hslot, h32, hmap, hnw, hinp⟩, h33, hmap33, hnw33, h34, hmap34, hnw34,
    hrt⟩ := h
  have hwr : (g 25).toNat ≤ x.stop := Nat.le_of_lt ht.2.1
  refine ⟨⟨hb, ht, hext.frame hx hwr hs fun a h hin ↦ (hx.mineOff hin).1 (hW a h), hdf, hslot, h32,
    fun j hj ↦ hk _ (hmap j hj), hnw, hinp.of_same fun i hi ↦ hs _ fun hw ↦
      (hx.blockOff (hrt.block (b := (g 32, 102400)) (by simp) (Run.inRange_add hi))).2.2.2
        (hW _ hw)⟩, h33, fun j hj ↦ hk _ (hmap33 j hj), hnw33, h34, fun j hj ↦ hk _ (hmap34 j hj),
    hnw34, hrt⟩

/-- The block's live blocks: no byte of the claim's stack. -/
theorem PB.notStack (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (h : PB x g d)
    {b : BitVec 64 × Nat} (hb : b ∈ [(g 34, 102400), (g 33, 102400), (g 32, 102400)]) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ scratchRet x.m0 x.S p :=
  (hx.blockOff (h.2.2.2.2.2.2.2.block hb hp)).2.2.2

/-- **Facts after a walk's writes in the frame's region**: the block's, the state and `u`, the
slot's done rounds. -/
theorem P694.frame (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} (h : P694 x g d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.S p) (hdf : d'.df = false) : P694 x g d' := by
  obtain ⟨hB, hst, hsl⟩ := h
  exact ⟨hB.frame hx hk hs hW hdf,
    hst.frame hs (fun p hw hin ↦ hB.notStack hx (b := (g 33, 102400)) (by simp) hin (hW p hw))
      (fun p hw hin ↦ hB.notStack hx (b := (g 34, 102400)) (by simp) hin (hW p hw)),
    hsl.frame hx hB.1.2.1 (by omega) hs fun p hw hin ↦ (hx.mineOff hin).1 (hW p hw)⟩

/-- The ghosts below the edge's first new one are the cut's. -/
theorem gOf_low {σ : List (Nat × Sym)} {n : Nat} (hσ : ∀ q ∈ σ, n ≤ q.1) (env : Env) {j : Nat}
    (hj : j < n) : gOf σ env j = env.vars j := by
  have hl : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, v⟩ := q
      have hq := hσ (a, v) List.mem_cons_self
      simp only [List.lookup, beq_eq_false_iff_ne.mpr (show j ≠ a by simp at hq; omega)]
      exact ih fun q' h ↦ hσ q' (List.mem_cons_of_mem _ h)
  simp only [gOf, sv, hl, Option.getD_none]
  rfl

/-- The block's facts depend on the ghosts below `38` only. -/
theorem PB.congr {g g' : Nat → BitVec 64} (he : ∀ j < 38, g' j = g j) {d : MachineData}
    (h : PB x g d) : PB x g' d := by
  have e : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37], g' j = g j :=
    fun j hj ↦ he j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
  simp only [PB, PT, BaseG, FrameG, TaskG, SlotG, InpOk, e 20 (by simp), e 21 (by simp),
    e 22 (by simp), e 23 (by simp), e 24 (by simp), e 25 (by simp), e 26 (by simp), e 28 (by simp),
    e 29 (by simp), e 32 (by simp), e 33 (by simp), e 34 (by simp), e 35 (by simp),
    e 36 (by simp), e 37 (by simp)]
  exact h

/-- **After the slice**: the walk stores the task plus one and reaches round `0`'s copy
(`c654`). -/
theorem c653_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c653 (P653 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g))
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hh x) c654 (P653 x) g' st' (rtRel x.Oth) ∧ SameT g g') st := by
  obtain ⟨hB, hst⟩ := hA.p
  have hb := hB.1.1
  have f20 := hb.1.1
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl rfl hb (blks g)) (cuts := cuts) (jt := jumpTable code) w653 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c653.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 176, 184)]) w653_within
  have hWs : ∀ a, InLim env [(4, 176, 184)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := c653) (by rfl) f20 (by decide) h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hdf : st1.data.df = false := hm.df.trans hB.1.2.2.2.1
  have hab := base_aliases_bounds (k := k) (d := st1.data) (B := c654) hx (by rfl) rfl rfl
    (g := gOf [] env) hb fun q hq ↦ by cases hq
  exact .done _ ⟨_, hA.nextF hm hpc (B := c654) (σ := []) (p := 9) (lim := [(4, 176, 184)])
    w653_edge (fresh2_none (by decide)) hab.1 hab.2
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w653_cov (H' := Hh x (gOf [] env)) fun a h ↦ h)
    ⟨hB.frame hx hk1 hW hWs hdf, hst.frame hW
      (fun p hw hin ↦ hB.notStack hx (b := (g 33, 102400)) (by simp) hin (hWs p hw))
      (fun p hw hin ↦ hB.notStack hx (b := (g 34, 102400)) (by simp) hin (hWs p hw))⟩, rfl, rfl⟩

/-- **A call of the `lanes` closure on a block that the claim holds**, inside the claim's segment. -/
theorem Ok.lanesRun (hx : Ok x) (hlanes : FcLanesSpec x.rt x.S') {m1 : MachineData} (hrsp : rspOf m1 = x.fr - 8#64)
    {bs : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (hb : b ∈ bs) (hn : b.2 = 102400 := by rfl) :
    SpecR (x.tr bs) (Kraken.label! ProverAsm.Witness.X64.Lanes.fcLanesLabel) (fun m ↦ m = m1 ∧ FcLanesPre x.S' b.1 m) (FcLanesPost x.S') := by
  rintro _ ⟨rfl, hpre⟩
  refine run_mono (fun q hq ↦ ?_) (fun q hq ↦ (ownStk (hx.calleeRet hrsp hq)).2) (hlanes b.1 _ hpre)
  rcases hq with h | ⟨t, ht, h⟩ | h
  · exact (ownBlk hb (hn ▸ h)).1
  · exact .inl (hx.tabOff q ⟨t, List.mem_append_left _ (List.mem_append_right _ ht), h⟩).2.1
  · exact (ownStk (hx.calleeRet hrsp h)).1

/-- **The first `lanes` call**: from `c694`, the call reaches `c696`; the closure changes only its
stack. -/
theorem c694_step (hp : Placed code k) (hx : Ok x) (hlanes : FcLanesSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) c694 (P694 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g))
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hb x) c696 (P694 x) g' st' (rtRel x.Oth) ∧ SameT g g') st := by
  have hP := hA.p
  obtain ⟨hB, hst, hsl⟩ := hA.p
  have hb := hB.1.1
  have f20 := hb.1.1
  have hH : ∀ a, Hb x g a → InRange x.ext (extBytes x) a := fun a h ↦ hx.exts_in h
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl rfl hb (blks g)) (cuts := cuts) (jt := jumpTable code) w694 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c694.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 8)]) w694_within
  have hWs : ∀ a, InLim env [(4, 0, 8)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := c694) (by rfl) f20 (by decide) h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptOff x.Oth x.m0.dmem st1.data.dmem := (hA.kept.trans hk1).off
  have hdf : st1.data.df = false := hm.df.trans hB.1.2.2.2.1
  have hP1 := hP.frame hx hk1 hW hWs hdf
  have hrsp : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ w694_regs.1]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (region4At (c := c694) (by rfl)), f20,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hfr := hx.fr_toNat
  have htab := hx.tablesAt hA (by rfl) rfl f20 hH
  have hpre : FcLanesPre x.S' (g 33) st1.data := by
    refine ⟨hm.regs .rdi _ w694_regs.2, hP1.1.2.2.1, hP1.1.2.2.2.1, fun t ht ↦ ?_, fun p hp ↦ ?_,
      (hx.heapCall (st := st1) hrsp hk0 hdf).stack, ?_, hdf⟩
    · have hmem : t ∈ fcRdTables := List.mem_append_left _ (List.mem_append_right _ ht)
      obtain ⟨hby, hnw, hal⟩ := htab t hmem
      refine ⟨fun i hi ↦ ?_, hnw, hal⟩
      rw [hW _ fun h ↦ (hx.tabOff _ ⟨t, hmem, Run.inRange_add hi⟩).1 (hWs _ h)]
      exact hby i hi
    · have hs := hx.calleeRet hrsp hp
      refine ⟨fun hin ↦ hB.notStack hx (b := (g 33, 102400)) (by simp) hin hs, fun ⟨t, ht, hin⟩ ↦
        (hx.tabOff p ⟨t, List.mem_append_left _ (List.mem_append_right _ ht), hin⟩).1 hs⟩
    · rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
      simp only [Ctx.rsp0] at *
      omega
  have hpc' : Stop.Ok env k st1 (.call ProverAsm.Witness.X64.Lanes.fcLanesLabel c696.i) := hpc
  refine (At2.callR hA hm hpc' (B := c696) (hx.lanesRun hlanes hrsp (b := (g 33, 102400)) (by simp)) ⟨rfl, hpre⟩ rfl (σ := []) (res := [])
    (resM := []) (p := 9) (lim := [(4, 0, 8)]) (clim := []) (cp := [])
    (Rc := scratch st1.data x.S') w694_call fun st2 ⟨hsame, hsv, hdf2⟩ ↦ ?_).monoR
    fun st2 h ↦ ⟨_, h, rfl, rfl⟩
  have hs2 : ∀ a, scratch st1.data x.S' a → scratchRet x.m0 x.S a := fun a h ↦
    hx.calleeRet hrsp (by simp only [scratch, scratchRet, InRange] at h ⊢; omega)
  refine ⟨⟨hsame.mono fun a h ↦ .inr (.inl h), fun a h ↦ .inl (.inl (hx.callee_out hrsp h).2),
      fun r b n hr i hi h ↦ hx.fixed_callee (regions_fixed hx hA rfl rfl hb hr hi) hrsp h, Kept.toRel hsv.2,
      hsv.1⟩, (fun c hc ↦ absurd hc List.not_mem_nil), fresh2_none (by decide),
    (base_aliases_bounds (k := k) (d := st2.data) (B := c696) hx (by rfl) rfl rfl hb
      fun q hq ↦ by cases hq).1,
    (base_aliases_bounds (k := k) (d := st2.data) (B := c696) hx (by rfl) rfl rfl hb
      fun q hq ↦ by cases hq).2, fun a h ↦ ?_, hP1.frame hx hsv.2 hsame hs2 hdf2⟩
  rcases h with h | h
  · exact .inl (covered_all (gC_gok _ _ _ _ _) w694_cov h)
  · exact .inr (.inl h)

/-- **To the round loop**: from `c696`, the walk stores the round loop's frame words and reaches
its first round (`c725`). -/
theorem c696_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) c696 (P694 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g))
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hb x) c725 (P725 x) g' st' (rtRel x.Oth) ∧ SameT g g') st := by
  have hP := hA.p
  have hB := hP.1
  have hb := hB.1.1
  have f20 := hb.1.1
  obtain ⟨s35, s36, s37⟩ := hB.1.2.2.2.2.1
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl rfl hb (blks g)) (cuts := cuts) (jt := jumpTable code) w696 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c696.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf
    (lim := [(4, 104, 112), (4, 136, 144), (4, 184, 208), (4, 232, 240)]) w696_within
  have hWs : ∀ a, InLim env [(4, 104, 112), (4, 136, 144), (4, 184, 208), (4, 232, 240)] a →
      scratchRet x.m0 x.S a := fun a h ↦ hx.limIn (c := c696) (by rfl) f20 (by decide) h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hdf : st1.data.df = false := hm.df.trans hB.1.2.2.2.1
  obtain ⟨hB1, hst1, hsl1⟩ := hP.frame hx hk1 hW hWs hdf
  have e : ∀ j < 38, gOf σ725 env j = g j := fun j hj ↦ gOf_low (by decide) env hj
  have hb' : BaseG x (gOf σ725 env) := (PB.congr e hB1).1.1
  have hab := base_aliases_bounds (k := k) (d := st1.data) (B := c725) hx (by rfl) rfl rfl hb'
    fun q hq ↦ by cases hq
  have e38 : (gOf σ725 env 38).toNat = 1 := rfl
  refine .done _ ⟨_, hA.nextF hm hpc (B := c725) (σ := σ725) (p := 9)
    (lim := [(4, 104, 112), (4, 136, 144), (4, 184, 208), (4, 232, 240)]) w696_edge
    (fresh2_none (by decide)) hab.1 hab.2
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w696_cov (H' := Hb x (gOf σ725 env)) fun a h ↦ by
      show x.Exts x.start ((gOf σ725 env 25).toNat + 1) a
      rw [e 25 (by decide)]; exact h)
    ⟨PB.congr e hB1, ⟨Nat.le_of_eq e38.symm, by rw [e38]; decide, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by rw [e38]; unfold RoundSt; rw [e 33 (by decide), e 34 (by decide), e 25 (by decide)]
         exact hst1,
      by rw [e38, e 25 (by decide)]; exact hsl1⟩, rfl, rfl⟩
  · show 63#64 + (g 35 + g 36 * 8#64) = _
    rw [e38, e 25 (by decide), s35, s36, slotBase_eq, slotRound_succ]
  · show g 34 - (g 35 + g 36 * 8#64) = gOf σ725 env 34 - _
    rw [e38, e 25 (by decide), e 34 (by decide), s35, s36, slotBase_eq, slotRound_succ]
  · show g 36 * 8#64 = gOf σ725 env 36 * 8#64
    rw [e 36 (by decide)]
  · show -(g 36 * 8#64) = -(gOf σ725 env 36 * 8#64)
    rw [e 36 (by decide)]
  · show g 34 + 32#64 = gOf σ725 env 34 + 32#64
    rw [e 34 (by decide)]
  · show 32#64 + g 33 = 32#64 + gOf σ725 env 33
    rw [e 33 (by decide)]


end

end

end ProverAsm.Witness.X64.Tramp.Fc
