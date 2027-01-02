module

public import ProverX64V3Clmul.Execute.WalkMem.EntryPre
public import ProverX64V3Clmul.Execute.WalkMem.EntryWalks
public import ProverX64V3Clmul.Shim.Start

/-!
# `walk::<Mem>`'s prologue (x86-64)

`entry_piece`: `Pieces.entry`, from `WalkMemPre` at the entry to the loop's head (`.LBB484_1`,
126) in `LoopInv`, along `wEntry` (`EntryWalks.lean`), in the environment of the entry
(`entryEnv`: the loop's fixed regions, then the plan's words `8` to `80`, the stop, the
program's word `16`).

The leaf's facts (`Match.wordAt_wrote`, `load_at`): each fixed local the prologue writes is the
word the precondition gives; the frame and the `Run` are the only memory written
(`leaf_agree`), so `Held` holds (`WalkMemPre.held_entry`) and the run is a runtime `Frame` with
nothing given (`leaf_frame`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan walk walkEmits maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (RunAt runBytes walkResBytes)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt)

/-! ## Words a walk wrote -/

public section

theorem addk (a : BitVec 64) {x y z : Nat} (h : x + y = z) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 z := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

/-- **A word a leaf wrote**: the `n` bytes at `o` of region `r` are `v`'s. -/
theorem wordAt_wrote [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {r o n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {v : Sym} (hw : wrote S.mem r o n v = true)
    (ho : o + n ≤ sz) {x : Nat} (hx : (v.eval env).toNat = x) (hxl : x < 256 ^ n) :
    WordAt m'.dmem (b + BitVec.ofNat 64 o) n x := by
  have hb' := hm.bytesAt_write hb ho (wrote_spec hw)
  subst hx
  refine wordAt_of_digits hxl fun i hi ↦ ?_
  have := hb' i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [this, Sym.byteOf, Nat.pow_mul]

/-- **A load's value**, from a word at its address. -/
theorem load_eq [Kraken.Labels] {env : Env} {r off n v : Nat} {b a : BitVec 64} (hb : env.base r = b)
    (ha : b + BitVec.ofNat 64 off = a) (h : WordAt env.mem0 a n v) :
    (Sym.load r off n).eval env = BitVec.ofNat 64 v := by
  show env.load r off n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, ha, h.2]

theorem pow_le64 {n : Nat} (hn : n ≤ 8) : 256 ^ n ≤ 2 ^ 64 := by
  rw [show (2 : Nat) ^ 64 = 256 ^ 8 from rfl]; exact Nat.pow_le_pow_right (by decide) hn

/-- A load's value as a number, from a word at its address. -/
theorem load_at [Kraken.Labels] {env : Env} {r off n v : Nat} {b a : BitVec 64} (hb : env.base r = b)
    (ha : b + BitVec.ofNat 64 off = a) (h : WordAt env.mem0 a n v) (hn : n ≤ 8) :
    ((Sym.load r off n).eval env).toNat = v ∧ v < 256 ^ n := by
  have hlt := lt_of_wordAt h
  refine ⟨?_, hlt⟩
  rw [load_eq hb ha h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := pow_le64 hn; omega)]

/-- A load of `n ≤ 8` bytes is below `256 ^ n`. -/
theorem load_lt [Kraken.Labels] {env : Env} {r off n : Nat} (hn : n ≤ 8) :
    ((Sym.load r off n).eval env).toNat < 256 ^ n := by
  show (env.load r off n).toNat < _
  have hw := Shim.wordOf_lt' env.mem0 (env.base r + BitVec.ofNat 64 off) n
  have := pow_le64 hn
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hw

/-- A 4-byte word, the low half of an 8-byte one below `2^32`. -/
theorem wordAt_four {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 32) :
    WordAt d a 4 v :=
  ⟨fun i hi ↦ h.1 i (by omega), by rw [Shim.wordOf_four, h.2, Nat.mod_eq_of_lt hv]⟩

/-- The step limit the prologue computes, `max(steps, MAX_STEPS)`. -/
def stepLimit (steps : Nat) : Nat := if steps < 134217729 then 134217728 else steps

theorem maxSteps_eq : maxSteps = 134217728 := by
  show min (2 ^ 30 / 8) ((2 ^ 32 - 2) / 30) = 134217728
  norm_num

theorem limitOk_stepLimit (steps : Nat) : LimitOk (stepLimit steps) steps := by
  unfold LimitOk stepLimit
  rw [maxSteps_eq]
  split_ifs <;> omega

theorem a3 (a : BitVec 64) {x y z w : Nat} (h : x + y + z = w) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 z = a + BitVec.ofNat 64 w := by
  rw [addk a rfl, addk a h]

theorem lt256 (v : BitVec 64) : v.toNat < 256 ^ 8 := v.isLt

/-- **A frame slot a leaf wrote** (slot `o` at `o + 8` of region `0`). -/
theorem slot_of [Kraken.Labels] {c : Ctx} {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes)) {o n : Nat}
    {v : Sym} (hw : wrote S.mem 0 (o + 8) n v = true) (ho : o + 8 + n ≤ frameBytes) {x : Nat}
    (hx : (v.eval env).toNat = x) (hxl : x < 256 ^ n) : WordAt m'.dmem (c.slot o) n x := by
  have := wordAt_wrote hm hb0 hw ho hx hxl
  have e : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := by simpa using (c.slot_add o 0).symm
  rwa [e] at this


end

/-! ## The environment -/

section
variable [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan}
  {prog : LeanIsaProgram} {x : Mem GPow × Run × Array LeanVM.Semantics.KeccakState}
  {es : List ProverAsm.Model.Trace.Emit} {stop : ProverAsm.Model.Execute.Stop} {bl : List Region}
  {tb : Option GPowHdr} {m : MachineData} {ph : PlanHdr}

local notation "cE" => entryCtx K rt S m plan prog ph stop

/-- The prologue's extra regions: the plan's words `8` to `80`, the stop, the program's word
`16`. -/
public def entryEx (m : MachineData) (ph : PlanHdr) : List Region :=
  [(reg m .rsi + 8#64, 72), (reg m .r9, 24), (ph.program + 16#64, 8)]

/-- **The prologue's environment.** -/
public abbrev entryEnv (c : Ctx) (m : MachineData) (ph : PlanHdr) : Env :=
  c.env m (entryEx m ph) entryRo 0

public section

omit [Host] in
theorem env_wf_of [Kraken.Labels] {c : Ctx} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hmap : ∀ r ∈ c.fixedRegs, Mapped m.dmem r.1 r.2) (hd : Disjoint c.fixedRegs)
    (hex : ∀ e ∈ ex, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hfix : ∀ e ∈ ex, ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2)
    (hro : ∀ j < ex.length, 5 + j ∈ ro) : (c.env m ex ro ret).WFRo := by
  have hlen : c.fixedRegs.length = 5 := rfl
  have hfa : ∀ {i j : Nat} {a b : Region}, i ≠ j → c.fixedRegs[i]? = some a →
      c.fixedRegs[j]? = some b → Apart a.1 a.2 b.1 b.2 := by
    intro i j a b hij ha hb
    have hp' := List.pairwise_iff_getElem.mp hd.2
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact hp' i j hi hj hlt
    · exact (hp' j i hj hi hlt).symm
  refine Env.wf_of_ro (allOf_forall fun e he ↦ ?_) fun r r' b b' n n' hro' hne hb hb' ↦ ?_
  · change e ∈ c.fixedRegs ++ ex at he
    rcases List.mem_append.mp he with he | he
    · exact ⟨hmap e he, hd.1 e he⟩
    · exact hex e he
  · change (c.fixedRegs ++ ex)[r]? = some (b, n) at hb
    change (c.fixedRegs ++ ex)[r']? = some (b', n') at hb'
    by_cases hr : r < 5 <;> by_cases hr' : r' < 5
    · rw [List.getElem?_append_left (by omega)] at hb hb'
      exact hfa hne hb hb'
    · rw [List.getElem?_append_left (by omega)] at hb
      rw [List.getElem?_append_right (by omega)] at hb'
      exact (hfix _ (List.mem_of_getElem? hb') _ (List.mem_of_getElem? hb)).symm
    · rw [List.getElem?_append_right (by omega)] at hb
      exact absurd (hro (r - 5) (by rw [hlen] at hb; exact (List.getElem?_eq_some_iff.mp hb).1))
        (by rw [show 5 + (r - 5) = r by omega]; exact hro')
    · rw [List.getElem?_append_right (by omega)] at hb
      exact absurd (hro (r - 5) (by rw [hlen] at hb; exact (List.getElem?_eq_some_iff.mp hb).1))
        (by rw [show 5 + (r - 5) = r by omega]; exact hro')

end

namespace WalkMemPre

variable (P : WalkMemPre K rt S σ plan prog x es stop bl tb m)
include P

public section

/-- The loop's regions at the entry: the frame and the written regions, pairwise apart. -/
theorem entry_disj : Disjoint ((cE).frameReg :: wRegs m bl) :=
  ⟨fun _ hr ↦ (List.mem_cons.mp hr).elim (fun h ↦ h ▸ P.frame_noWrap) P.wRegs_noWrap,
    List.pairwise_cons.mpr ⟨fun _ hr ↦ P.frame_apart hr, P.disj.2⟩⟩

omit [Host] P in
theorem fixed_sub : (cE).fixedRegs.Sublist ((cE).frameReg :: wRegs m bl) :=
  List.Sublist.cons_cons _ (List.sublist_append_left _ _)

theorem fixed_disj : Disjoint (cE).fixedRegs :=
  ⟨fun r hr ↦ P.entry_disj.1 r ((fixed_sub (K := K) (rt := rt) (S := S) (plan := plan) (prog := prog) (stop := stop) (ph := ph) (m := m) (bl := bl)).subset hr), P.entry_disj.2.sublist (fixed_sub (K := K) (rt := rt) (S := S) (plan := plan) (prog := prog) (stop := stop) (ph := ph) (m := m) (bl := bl))⟩

theorem fixed_mapped : ∀ r ∈ (cE).fixedRegs, Mapped m.dmem r.1 r.2 := by
  intro r hr
  simp only [Ctx.fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact P.frame_mapped
  · exact P.res
  · exact P.objsMapped.1
  · exact P.objsMapped.2.1
  · exact P.objsMapped.2.2

/-- A range whose bytes are neither written nor on the entry's stack is apart from the fixed
regions. -/
theorem ex_apart {e : Region} (hnw : NoWrap e.1 e.2) (hpos : 0 < e.2)
    (h : ∀ i < e.2, ¬ WalkW m bl (e.1 + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m (S + walkFrame) (e.1 + BitVec.ofNat 64 i)) :
    ∀ r ∈ (cE).fixedRegs, Apart e.1 e.2 r.1 r.2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact apart_of_forall hnw P.frame_noWrap hpos (Nat.zero_lt_succ _) fun j hj hin ↦
      (h j hj).2 (P.frame_scratch hin)
  · have hr' : r ∈ wRegs m bl := List.mem_append_left _ hr
    exact apart_of_forall hnw (P.wRegs_noWrap hr') hpos (P.wRegs_pos hr') fun j hj hin ↦
      (h j hj).1 ⟨r, hr', hin⟩

/-- Bytes the plan reads are neither written nor on the entry's stack. -/
theorem reads_free {p : BitVec 64} (hp : K.reads p) :
    ¬ WalkW m bl p ∧ ¬ scratchRet m (S + walkFrame) p :=
  ⟨fun hw ↦ (P.wOk p hw).2.2.1 hp, (P.readsOk p hp).2.2.1⟩

omit [Host] P in
/-- The program's word `16`'s bytes, among the plan's reads. -/
theorem prog16 (hsh : K.Shared m.dmem (reg m .rsi) plan prog ph) :
    NoWrap (ph.program + 16#64) 8 ∧ ∀ i < 8, K.reads (ph.program + 16#64 + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hr⟩ := K.shared_prog _ _ _ _ _ hsh
  have e : ph.program + 16#64 = ph.program + 8#64 + 8#64 := (addk ph.program (x := 8) (y := 8) (z := 16) rfl).symm
  refine ⟨?_, fun i hi ↦ ?_⟩
  · unfold NoWrap at hnw ⊢
    rw [e, toNat_add_of_lt (by omega)]
    omega
  · have := hr (8 + i) (by omega)
    rw [addk _ (show 8 + (8 + i) = 16 + i by omega)] at this
    rwa [addk _ (show 16 + i = 16 + i from rfl)]

/-- **The prologue's environment is well formed.** -/
theorem env_wf (hsh : K.Shared m.dmem (reg m .rsi) plan prog ph) :
    (entryEnv cE m ph).WFRo := by
  obtain ⟨hnw5, hr5⟩ := K.shared_hdr _ _ _ _ _ hsh
  obtain ⟨hnw7, hr7⟩ := prog16 hsh
  refine env_wf_of P.fixed_mapped P.fixed_disj (fun e he ↦ ?_) (fun e he ↦ ?_) (fun j hj ↦ ?_)
  · simp only [entryEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨fun i hi ↦ (P.readsOk _ (hr5 i hi)).1, hnw5⟩
    · exact ⟨P.stopOk.1, P.stopOk.2.1⟩
    · exact ⟨fun i hi ↦ (P.readsOk _ (hr7 i hi)).1, hnw7⟩
  · simp only [entryEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact P.ex_apart hnw5 (Nat.zero_lt_succ _) fun i hi ↦ P.reads_free (hr5 i hi)
    · exact P.ex_apart P.stopOk.2.1 (Nat.zero_lt_succ _) fun i hi ↦
        P.stopOk.2.2 _ (inRange_off0 hi)
    · exact P.ex_apart hnw7 (Nat.zero_lt_succ _) fun i hi ↦ P.reads_free (hr7 i hi)
  · simp only [entryEx, List.length_cons, List.length_nil] at hj
    simp only [entryRo, List.mem_cons, List.not_mem_nil, or_false]
    omega

omit P in
/-- The regions' bases. -/
theorem env_regions :
    (entryEnv cE m ph).regions[0]? = some ((cE).R - 8#64, frameBytes) ∧
    (entryEnv cE m ph).regions[1]? = some (reg m .rdi, walkResBytes) ∧
    (entryEnv cE m ph).regions[2]? = some (reg m .rdx, memBytes) ∧
    (entryEnv cE m ph).regions[3]? = some (reg m .rcx, runBytes) ∧
    (entryEnv cE m ph).regions[4]? = some (reg m .r8, 24) ∧
    (entryEnv cE m ph).regions[5]? = some (reg m .rsi + 8#64, 72) ∧
    (entryEnv cE m ph).regions[6]? = some (reg m .r9, 24) ∧
    (entryEnv cE m ph).regions[7]? = some (ph.program + 16#64, 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit P in
/-- **The machine at the entry matches `entryS`.** -/
theorem entry_match (hsh : K.Shared m.dmem (reg m .rsi) plan prog ph) :
    Match (entryEnv cE m ph) entryS m := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := env_regions (K := K) (rt := rt) (S := S) (plan := plan) (prog := prog) (stop := stop) (ph := ph) (m := m)
  have hPA := K.shared_plan _ _ _ _ _ hsh
  have hp0 : ∀ {j : Nat} {b : BitVec 64} {sz : Nat}, (entryEnv cE m ph).regions[j]? = some (b, sz) →
      (Sym.ptr j 0).eval (entryEnv cE m ph) = b := fun hb ↦ by
    show (entryEnv cE m ph).base _ + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb]; exact BitVec.add_zero _
  have hprog : (Sym.load 5 64 8).eval (entryEnv cE m ph) = ph.program := by
    rw [load_eq (Env.base_eq h5) (addk _ (show 8 + 64 = 72 from rfl)) hPA.program,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine match_ofMachine_ro (by
      show RegionsOk (((cE).fixedRegs ++ entryEx m ph).map (·.2)) _
      exact regionsOk_snd _) ⟨?_, (hp0 h1).symm, (hp0 h2).symm, (hp0 h3).symm,
    (hp0 h4).symm, ?_, (hp0 h6).symm, trivial⟩ trivial trivial ⟨?_, trivial⟩
  · show rspOf m = (entryEnv cE m ph).base 0 + BitVec.ofInt 64 2688
    rw [Env.base_eq h0]
    show rspOf m = rspOf m - 2680#64 - 8#64 + BitVec.ofInt 64 2688
    rw [BitVec.sub_sub, show (2680#64 : BitVec 64) + 8#64 = 2688#64 from rfl,
      show BitVec.ofInt 64 2688 = 2688#64 from rfl, BitVec.sub_add_cancel]
  · show reg m .rsi = (entryEnv cE m ph).base 5 + BitVec.ofInt 64 (-8)
    rw [Env.base_eq h5, BitVec.add_assoc,
      show (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  · show (Sym.load 5 64 8).eval (entryEnv cE m ph) = (entryEnv cE m ph).base 7 + BitVec.ofInt 64 (-16)
    rw [hprog, Env.base_eq h7, BitVec.add_assoc,
      show (16#64 : BitVec 64) + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]

/-- **The leaf's writes**: memory changed only in the frame's first `2688` bytes and the
`Run`. -/
theorem leaf_agree (hsh : K.Shared m.dmem (reg m .rsi) plan prog ph) {m' : MachineData}
    (hm : Match (entryEnv cE m ph) wEntry.S0 m') :
    Kept m.dmem m'.dmem ∧ ∀ p, ¬ InRange ((cE).R - 8#64) 2688 p →
      ¬ InRange (reg m .rcx) runBytes p → m'.dmem.get? p = m.dmem.get? p := by
  have hwf := P.env_wf hsh
  obtain ⟨h0, -, -, h3, -⟩ := env_regions (K := K) (rt := rt) (S := S) (plan := plan) (prog := prog) (stop := stop) (ph := ph) (m := m)
  have hs := hm.sameOutside_within hwf wEntry_regs.2.2.2.2.2.2.2
  refine ⟨hm.kept_ro hwf, fun p hf hr ↦ hs p ?_⟩
  rintro ⟨q, hq, b, sz, hb, hlo, hhi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have hnw := P.frame_noWrap (ph := ph)
  unfold NoWrap at hnw
  rcases hq with rfl | rfl
  · dsimp only at hb hlo hhi
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact hf (by rw [inRange_iff (by simp only [frameBytes, walkFrame] at hnw; omega)]; omega)
  · dsimp only at hb hlo hhi
    rw [h3, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have := P.run_noWrap
    unfold NoWrap at this
    exact hr (by rw [inRange_iff this]; simp only [runBytes]; omega)

/-- The leaf's writes, off the entry's stack and the `Run`. -/
theorem leaf_eoff (hsh : K.Shared m.dmem (reg m .rsi) plan prog ph) {m' : MachineData}
    (hm : Match (entryEnv cE m ph) wEntry.S0 m') :
    ∀ p, (¬ InRange ((cE).R - 8#64) frameBytes p ∧ ¬ InRange (reg m .rcx) runBytes p) ∨
      EOff m S p → m'.dmem.get? p = m.dmem.get? p := by
  intro p hp
  refine (P.leaf_agree hsh hm).2 p (fun h ↦ ?_) (fun h ↦ ?_)
  · rcases hp with hp | hp
    · exact hp.1 (inRange_mono (by decide) h)
    · exact hp.1 (P.frame_scratch (inRange_mono (by decide) h))
  · rcases hp with hp | hp
    · exact hp.2 h
    · exact hp.2 h

/-- **The prologue's run is a runtime frame**: the frame and the `Run` written, nothing given. -/
theorem leaf_frame (hsh : K.Shared m.dmem (reg m .rsi) plan prog ph) {m' : MachineData}
    (hm : Match (entryEnv cE m ph) wEntry.S0 m') :
    KeccakGkr.Frame rt σ σ (fun p ↦ InRange ((cE).R - 8#64) frameBytes p ∨
      InRange (reg m .rcx) runBytes p) (fun _ ↦ False) m m' := by
  obtain ⟨hk, -⟩ := P.leaf_agree hsh hm
  have hag := P.leaf_eoff hsh hm
  have hno : ∀ p, σ.own p → ¬ InRange ((cE).R - 8#64) frameBytes p ∧
      ¬ InRange (reg m .rcx) runBytes p := fun p ho ↦
    ⟨fun hf ↦ P.rt.2.2.2.1 p (P.frame_scratch hf) ho, fun hr ↦ (P.wOk p (run_walkW hr)).1 ho⟩
  have hs : SameOutside m.dmem m'.dmem (fun p ↦ InRange ((cE).R - 8#64) frameBytes p ∨
      InRange (reg m .rcx) runBytes p) := fun p hp ↦
    hag p (.inl ⟨fun h ↦ hp (.inl h), fun h ↦ hp (.inr h)⟩)
  refine ⟨fun p _ hp ↦ hk p hp, rt.inv_frame σ _ _ P.rt.2.1 fun p ho ↦ hag p (.inl (hno p ho)),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept P.rt.2.2.1 hk,
    fun p hp ↦ hs p fun h ↦ hp (.inr (.inl h)), fun p h ↦ .inl h,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside P.rt.2.2.2.2.1 hs fun l hl i hi h ↦ ?_, rfl, rfl⟩
  rcases h with h | h
  · exact P.rt.2.2.2.2.2 l hl i hi (P.frame_scratch h)
  · exact P.wGot l hl i hi (run_walkW h)

/-- **The loop's invariant at the leaf**: the prologue's leaf is at the loop's state of the entry
(`entryLS`), the step limit `stepLimit steps`. -/
theorem leaf_inv (hin : WalkIn stop x) (hbaby : BabyBlocksPos) (hsh : K.Shared m.dmem (reg m .rsi) plan prog ph)
    (hprog : WordAt m.dmem (reg m .rdx + 728#64) 8 ph.program.toNat) {hm0 : MemHdrs}
    {hs : VecHdr} {ent : Nat → BitVec 64 × Nat} {hc : VecHdr} {pcs : Nat} {rh : List RowsHdr}
    {hk : VecHdr} (O : EntryObjs K m (entryLS σ x es tb hm0 hs ent hc pcs rh hk))
    (hbl : bl = (entryLS σ x es tb hm0 hs ent hc pcs rh hk).blocks) {m' : MachineData}
    (hm : Match (entryEnv cE m ph) wEntry.S0 m') :
    LoopInv cE ⟨σ, x, es, bl, tb⟩ (stepLimit x.2.1.steps)
      (entryLS σ x es tb hm0 hs ent hc pcs rh hk) m' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := env_regions (K := K) (rt := rt) (S := S) (plan := plan) (prog := prog) (stop := stop) (ph := ph) (m := m)
  have hPA := K.shared_plan _ _ _ _ _ hsh
  have hR := O.run
  obtain ⟨hk', -⟩ := P.leaf_agree hsh hm
  have hag := P.leaf_eoff hsh hm
  have hfr := P.leaf_frame hsh hm
  obtain ⟨rsp, rdi, rdx, rcx, rax, rbp, r14, -⟩ := wEntry_regs
  obtain ⟨w8, w24, w40, w444, w704, w1224, w1360, w984, w2096, w992, w1424, w1440, w1272, w712,
    w1432, w1376, w1456, w1384, w1824, w1816, w1808, w2120, w1800, w2128, w2088, wtag, wspc, wsst,
    wpops, wsp, s0, s1, s2, s3, s4, s5⟩ := wEntry_slots
  obtain ⟨wfp, wnf, wrows, t0, t8, t16, t24, t32, t40, trs, t240⟩ := wEntry_taken
  have hp0 : ∀ {j : Nat} {b : BitVec 64} {sz : Nat}, (entryEnv cE m ph).regions[j]? = some (b, sz) →
      (Sym.ptr j 0).eval (entryEnv cE m ph) = b := fun hb ↦ by
    show (entryEnv cE m ph).base _ + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb]; exact BitVec.add_zero _
  have L5 : ∀ {off X v : Nat}, 8 + off = X → WordAt m.dmem (reg m .rsi + BitVec.ofNat 64 X) 8 v →
      ((Sym.load 5 off 8).eval (entryEnv cE m ph)).toNat = v ∧ v < 256 ^ 8 :=
    fun hX h ↦ load_at (Env.base_eq h5) (addk _ hX) h (le_refl _)
  have L3 : ∀ {off n v : Nat}, n ≤ 8 → WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 off) n v →
      ((Sym.load 3 off n).eval (entryEnv cE m ph)).toNat = v ∧ v < 256 ^ n :=
    fun hn h ↦ load_at (Env.base_eq h3) rfl h hn
  -- The `Run`'s fields.
  have hcap := L3 (off := 0) (le_refl _) (by rw [BitVec.add_zero]; exact hR.streams.1)
  have hsp := L3 (off := 8) (le_refl _) hR.streams.2.1
  have hsz := L3 (off := 16) (le_refl _) hR.streams.2.2.1
  have hccap := L3 (off := 24) (le_refl _) hR.counts.1
  have hcp := L3 (off := 32) (le_refl _) (by rw [← addk _ (show 24 + 8 = 32 from rfl)]; exact hR.counts.2.1)
  have hcl := L3 (off := 40) (le_refl _) (by rw [← addk _ (show 24 + 16 = 40 from rfl)]; exact hR.counts.2.2.1)
  have hst := L3 (off := 264) (le_refl _) hR.steps
  have hpc := L3 (off := 272) (by decide) hR.pc
  have hfp := L3 (off := 276) (by decide) hR.fp
  have hnf := L3 (off := 280) (by decide) hR.nextFree
  have hstLt : x.2.1.steps < 2 ^ 64 := hst.2
  -- `ending_pc`.
  have hsz0 := hPA.nonempty
  have hszl := hPA.fits
  have hL7 : (Sym.load 7 0 4).eval (entryEnv cE m ph) = BitVec.ofNat 64 plan.prog.size :=
    load_eq (Env.base_eq h7) (BitVec.add_zero _) (wordAt_four hPA.opsLen hszl)
  have hend : endS.eval (entryEnv cE m ph) = BitVec.ofNat 64 (plan.prog.size - 1) := by
    show BinOp.apply .sub .W32 ((Sym.load 7 0 4).eval (entryEnv cE m ph)) (BitVec.ofNat 64 1) = _
    rw [hL7]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega
  -- The limit.
  have hlim : limS.eval (entryEnv cE m ph) = BitVec.ofNat 64 (stepLimit x.2.1.steps) := by
    have hl : (Sym.load 3 264 8).eval (entryEnv cE m ph) = BitVec.ofNat 64 x.2.1.steps :=
      load_eq (Env.base_eq h3) rfl hR.steps
    show (if (!(CmpOp.apply .ult .W64 ((Sym.load 3 264 8).eval (entryEnv cE m ph))
      (BitVec.ofNat 64 134217729))) = true then (Sym.load 3 264 8).eval (entryEnv cE m ph)
      else BitVec.ofNat 64 134217728) = _
    rw [hl, ult64 hstLt (by norm_num)]
    unfold stepLimit
    by_cases h : x.2.1.steps < 134217729
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
  have hlimLt : stepLimit x.2.1.steps < 2 ^ 64 := by unfold stepLimit; split_ifs <;> omega
  -- The stop.
  have htag : WordAt m.dmem (reg m .r9) 4 (stopTag stop) := by
    have := P.stop
    cases stop <;> exact this.1
  have L6 : ∀ {off n v : Nat}, n ≤ 8 → WordAt m.dmem (reg m .r9 + BitVec.ofNat 64 off) n v →
      ((Sym.load 6 off n).eval (entryEnv cE m ph)).toNat = v ∧ v < 256 ^ n :=
    fun hn h ↦ load_at (Env.base_eq h6) rfl h hn
  have hsst := load_lt (env := entryEnv cE m ph) (r := 6) (off := 8) (n := 4) (by decide)
  have hsl : (Sym.load 3 8 8).eval (entryEnv cE m ph) = hs.ptr := by
    rw [load_eq (Env.base_eq h3) rfl hR.streams.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hstream : stopStreamS.eval (entryEnv cE m ph) = hs.ptr +
      BitVec.ofNat 64 (40 * ((Sym.load 6 8 4).eval (entryEnv cE m ph)).toNat) := by
    show BinOp.apply .add .W64 ((Sym.load 3 8 8).eval (entryEnv cE m ph))
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 ((Sym.load 6 8 4).eval (entryEnv cE m ph))
        (BinOp.apply .mul .W64 ((Sym.load 6 8 4).eval (entryEnv cE m ph)) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
    rw [hsl]
    generalize (Sym.load 6 8 4).eval (entryEnv cE m ph) = q at hsst ⊢
    obtain ⟨p, hp, rfl⟩ : ∃ p, p < 2 ^ 32 ∧ q = BitVec.ofNat 64 p :=
      ⟨q.toNat, by simpa using hsst, ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
    congr 2
    ring
  -- The return address.
  have hmapRet : Mapped m.dmem (rspOf m) 8 := fun i hi ↦ by
    have hN := P.stackN
    have hp : scratchRet m (S + walkFrame) (rspOf m + BitVec.ofNat 64 i) := by
      rw [KeccakGkr.scratchRet_iff (by simp only [walkFrame]; omega) hN.2,
        toNat_add_of_lt (by omega)]
      simp only [walkFrame]; omega
    unfold scratchRet InRange at hp
    have := P.rt.1.2.2 _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have hret : WordAt m'.dmem ((cE).slot 2680) 8 (retOf m).toBitVec.toNat := by
    have e : (cE).slot 2680 = rspOf m := BitVec.sub_add_cancel _ _
    rw [e]
    refine (Ends.wordAt_retOf hmapRet).of_agree fun i hi ↦ (P.leaf_agree hsh hm).2 _ ?_ ?_
    · have hN := P.stackN
      rw [inRange_iff (by rw [P.frame_toNat]; omega), P.frame_toNat,
        toNat_add_of_lt (by omega)]
      omega
    · intro hr
      refine (P.wOk _ (run_walkW hr)).2.1 ?_
      have hN := P.stackN
      rw [KeccakGkr.scratchRet_iff (by simp only [walkFrame]; omega) hN.2,
        toNat_add_of_lt (by omega)]
      simp only [walkFrame]; omega
  -- The leaf's machine.
  set env := entryEnv cE m ph with henv
  have rg : ∀ {r : Reg64} {v : Sym}, wEntry.S0.reg r = some v → reg m' r = v.eval env :=
    fun h ↦ hm.regs _ _ h
  have hrsp' : rspOf m' = (cE).R := by
    show reg m' .rsp = _
    rw [rg rsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    exact BitVec.sub_add_cancel _ _
  have hN := P.stackN
  have hRn := P.R_toNat (ph := ph)
  have hag' : ∀ p, EOff m S p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ hag p (.inr hp)
  have sl : ∀ {o n : Nat} {v : Sym}, wrote wEntry.S0.mem 0 (o + 8) n v = true →
      o + 8 + n ≤ frameBytes → ∀ {x : Nat}, (v.eval env).toNat = x → x < 256 ^ n →
      WordAt m'.dmem ((cE).slot o) n x :=
    fun {_ _ _} hw ho {_} hx hxl ↦ slot_of hm h0 hw ho hx hxl
  have r3 : ∀ {o n : Nat} {v : Sym}, wrote wEntry.S0.mem 3 o n v = true → o + n ≤ runBytes →
      ∀ {x : Nat}, (v.eval env).toNat = x → x < 256 ^ n →
      WordAt m'.dmem (reg m .rcx + BitVec.ofNat 64 o) n x :=
    fun {_ _ _} hw ho {_} hx hxl ↦ wordAt_wrote hm h3 hw ho hx hxl
  have lit : ∀ {v : Nat}, v < 2 ^ 64 → ((Sym.lit v).eval env).toNat = v := fun {v} h ↦ by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have pt : ∀ {j : Nat} {b : BitVec 64} {sz o : Nat}, env.regions[j]? = some (b, sz) →
      ((Sym.ptr j (o : Int)).eval env).toNat = (b + BitVec.ofNat 64 o).toNat := fun hb ↦ by
    rw [eval_ptr hb]
  have pt0 : ∀ {j : Nat} {b : BitVec 64} {sz : Nat}, env.regions[j]? = some (b, sz) →
      ((Sym.ptr j 0).eval env).toNat = b.toNat := fun hb ↦ by rw [hp0 hb]
  -- The `Run`'s placeholders.
  have hplaces : RunTaken m'.dmem (reg m .rcx) := by
    have z : ((Sym.lit 0).eval env).toNat = 0 := lit (by norm_num)
    have e8 : ((Sym.lit 8).eval env).toNat = 8 := lit (by norm_num)
    have e4 : ((Sym.lit 4).eval env).toNat = 4 := lit (by norm_num)
    have q0 : WordAt m'.dmem (reg m .rcx) 8 0 := by
      have := r3 (o := 0) t0 (by decide) z (by norm_num); rwa [BitVec.add_zero] at this
    refine ⟨⟨q0, r3 (o := 8) t8 (by decide) e8 (by norm_num), r3 (o := 16) t16 (by decide) z
        (by norm_num), le_refl _⟩, ⟨r3 (o := 24) t24 (by decide) z (by norm_num), ?_, ?_, le_refl _⟩,
      ⟨rfl, fun j hj ↦ ⟨0, ?_⟩⟩, fun j hj ↦ ?_, r3 (o := 240) t240 (by decide) (lit (by norm_num))
        (by norm_num)⟩
    · rw [addk _ (show 24 + 8 = 32 from rfl)]; exact r3 (o := 32) t32 (by decide) e4 (by norm_num)
    · rw [addk _ (show 24 + 16 = 40 from rfl)]; exact r3 (o := 40) t40 (by decide) z (by norm_num)
    · simp only [List.length_replicate] at hj
      obtain ⟨a0, a8, a16, a24⟩ := trs j hj
      simp only [List.getElem_replicate]
      refine ⟨⟨?_, ?_, ?_, le_refl _⟩, ?_, rfl, fun i hi ↦ absurd hi (by simp)⟩
      · rw [addk _ (show 48 + 32 * j = 48 + 32 * j from rfl)]
        exact r3 a0 (by simp only [runBytes]; omega) z (by norm_num)
      · rw [addk _ rfl, addk (reg m .rcx) (show 48 + (32 * j + 8) = 56 + 32 * j by omega)]
        exact r3 a8 (by simp only [runBytes]; omega) e8 (by norm_num)
      · rw [addk _ rfl, addk (reg m .rcx) (show 48 + (32 * j + 16) = 64 + 32 * j by omega)]
        exact r3 a16 (by simp only [runBytes]; omega) z (by norm_num)
      · rw [addk _ rfl, addk (reg m .rcx) (show 48 + (32 * j + 24) = 72 + 32 * j by omega)]
        exact r3 a24 (by simp only [runBytes]; omega) z (by norm_num)
    · exact r3 (trs j hj).2.2.2 (by simp only [runBytes]; omega) z (by norm_num)
  -- The `RowSet` copied to the frame.
  have hrows : ∀ i < 192, m'.dmem.get? ((cE).rows + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rcx + 48#64 + BitVec.ofNat 64 i) := by
    intro i hi
    have hk8 := wrote_spec (wrows (i / 8) (by omega)) (i % 8) (Nat.mod_lt _ (by decide))
    have e1 : (cE).rows + BitVec.ofNat 64 i = (cE).R - 8#64 + BitVec.ofNat 64 (1496 + 8 * (i / 8) + i % 8) := by
      rw [show 1496 + 8 * (i / 8) + i % 8 = 8 + (1488 + i) by omega, ← addk ((cE).R - 8#64) rfl,
        BitVec.sub_add_cancel, ← addk _ (show 1488 + i = 1488 + i from rfl)]
      rfl
    rw [e1, hm.mem 0 _ _ h0 _ (by simp only [frameBytes, walkFrame]; omega)]
    unfold memByte
    rw [hk8]
    show some (Sym.byteOf (env.load 3 (48 + 8 * (i / 8)) 8) (i % 8)) = _
    rw [byteOf_load (Nat.mod_lt _ (by decide)) (le_refl _), Env.base_eq h3,
      show 48 + 8 * (i / 8) + i % 8 = 48 + i by omega, addk (reg m .rcx) (show 48 + i = 48 + i from rfl)]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (P.objsMapped.2.1 (48 + i) (by simp only [runBytes]; omega))
    show some ((m.dmem.get? _).getD 0) = _
    rw [hy]; rfl
  have hfp' : WordAt m'.dmem ((cE).slot 92) 4 x.2.1.fp := sl wfp (by decide) hfp.1 hfp.2
  have hnf' : WordAt m'.dmem ((cE).slot 956) 4 x.2.1.nextFree := sl wnf (by decide) hnf.1 hnf.2
  have hH : Held cE (entryLS σ x es tb hm0 hs ent hc pcs rh hk) m'.dmem :=
    P.held_entry hbaby rfl rfl hbl O hsh hprog hk' hag' hfp' hnf' hrows hplaces
  -- The slots.
  have hslots : Slots cE (entryLS σ x es tb hm0 hs ent hc pcs rh hk) (stepLimit x.2.1.steps) m'.dmem := by
    refine ⟨fun w hw ↦ ?_, ?_, ?_⟩
    · replace hw := (List.mem_append.mp hw).resolve_right List.not_mem_nil
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · exact sl w8 (by decide) (pt0 h2) (lt256 _)
      · exact sl w24 (by decide) (pt0 h1) (lt256 _)
      · have := L5 (off := 64) rfl hPA.program; exact sl w40 (by decide) this.1 this.2
      · exact sl w444 (by decide) (by rw [hend, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
          (show plan.prog.size - 1 < 256 ^ 4 by norm_num; omega)
      · exact sl w704 (by decide) (pt (o := 48) h2) (lt256 _)
      · exact sl w1224 (by decide) (pt (o := 24) h2) (lt256 _)
      · exact sl w1360 (by decide) (pt (o := 72) h2) (lt256 _)
      · exact sl w984 (by decide) (pt0 h3) (lt256 _)
      · exact sl w2096 (by decide) (pt (o := 48) h3) (lt256 _)
      · have := L5 (off := 32) rfl hPA.listsLen; exact sl w992 (by decide) this.1 this.2
      · exact sl w1424 (by decide) (pt0 h4) (lt256 _)
      · exact sl w1440 (by decide) hcap.1 hcap.2
      · exact sl w1272 (by decide) hsp.1 hsp.2
      · exact sl w712 (by decide) hsz.1 hsz.2
      · exact sl w1432 (by decide) hccap.1 hccap.2
      · exact sl w1376 (by decide) hcp.1 hcp.2
      · exact sl w1456 (by decide) hcl.1 hcl.2
      · have := L3 (off := 240) (le_refl _) O.prof; exact sl w1384 (by decide) this.1 this.2
      · have := L5 (off := 0) rfl hPA.atPtr; exact sl w1824 (by decide) this.1 this.2
      · have := L5 (off := 8) rfl hPA.atLen; exact sl w1816 (by decide) this.1 this.2
      · have := L5 (off := 24) rfl hPA.listsPtr; exact sl w1808 (by decide) this.1 this.2
      · have := L5 (off := 48) rfl hPA.streamsPtr; exact sl w2120 (by decide) this.1 this.2
      · have := L5 (off := 56) rfl hPA.streamsLen; exact sl w1800 (by decide) this.1 this.2
      · exact sl w2128 (by decide) (by rw [hlim, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimLt]) hlimLt
      · exact sl w2088 (by decide) (lit (by norm_num)) (by norm_num)
    · have ht := L6 (off := 0) (n := 4) (by decide) (by rw [BitVec.add_zero]; exact htag)
      have hsst' := load_lt (env := env) (r := 6) (off := 8) (n := 4) (by decide)
      refine ⟨sl wtag (by decide) ht.1 ht.2, _, _, _, sl wspc (by decide) rfl
        (load_lt (by decide)), sl wsst (by decide) rfl (by have := hsst'; omega),
        sl wpops (by decide) rfl (load_lt (le_refl _)),
        sl wsp (by decide) (by rw [hstream]; rfl) (lt256 _), hsst', fun p q n hst ↦ ?_⟩
      have hS := P.stop
      have hst' : stop = .at p q n := hst
      rw [hst'] at hS
      obtain ⟨-, hp, hq, hn⟩ := hS
      exact ⟨(L6 (by decide) hp).1, (L6 (by decide) hq).1, (L6 (le_refl _) hn).1⟩
    · exact ⟨sl s0 (by decide) rfl (lt256 _), sl s1 (by decide) rfl (lt256 _),
        sl s2 (by decide) rfl (lt256 _), sl s3 (by decide) rfl (lt256 _),
        sl s4 (by decide) rfl (lt256 _), sl s5 (by decide) rfl (lt256 _), hret⟩
  -- The loop's state.
  have eS : S + walkFrame = S + 8 + 2680 := by simp only [walkFrame]
  have hrspR : rspOf m' = rspOf m - BitVec.ofNat 64 2680 := hrsp'
  have hR8 : (rspOf m').toNat = (rspOf m).toNat - 2680 := by rw [hrsp']; exact hRn
  have hN1 := hN.1
  have hW : walkFrame = 2688 := rfl
  have hon : On cE (entryLS σ x es tb hm0 hs ent hc pcs rh hk) (stepLimit x.2.1.steps) m' := by
    obtain ⟨hcs, hvt, hvo, hco⟩ := P.consts
    refine ⟨hrsp', ?_, (hm.df).trans P.df,
      KeccakGkr.RtPre.at_frame (eS ▸ P.rt) hfr (fun _ h ↦ h.elim) hrspR, ⟨?_, ?_, ?_, hco⟩, ⟨?_, ?_⟩,
      hH, hslots⟩
    · rw [hRn]; have := P.align; omega
    · exact HintsConsts.of_agree (n' := S + 8) hcs (fun p hp ↦ hag' p (P.const_off hp)) hN.1 (by rw [hR8]; omega)
        (by rw [hR8, hW]; omega) (by rw [hR8]; omega)
    · exact ⟨hvt.1.of_agree fun i hi ↦ hag' _ (P.vtable_off (inRange_off0 hi)), hvt.2⟩
    · exact hvo.of_stack (n' := S + 8) hN.1 (by rw [hR8]; omega) (by rw [hR8, hW]; omega)
        (by rw [hR8]; omega)
    · unfold TableOffStack; rw [hrsp']; exact P.apart_callee P.table.2.1
    · intro hb htb b hbm
      rw [hrsp']; exact P.apart_callee (P.table.2.2 hb htb b hbm)
  refine ⟨hon, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨P.rt.2.2.1, P.live, P.rt.1, P.table.1⟩, ?_, fun _ ↦ rfl, ?_, ?_,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun h0 ↦ memFull_emptyWords O.mem h0,
      hprog⟩,
    ⟨rfl, rfl⟩, limitOk_stepLimit _, hpc.2, P.fpLt, P.planWF, P.ins, P.counts, P.cnts, ⟨P.streamsLen, hin.stopIn⟩, hin.sizes⟩
  · rw [rg rdi, load_eq (Env.base_eq h3) rfl hR.pc]
  · rw [rg rdx, hend]; rfl
  · rw [rg rcx, load_eq (Env.base_eq h3) rfl hR.steps]
  · rw [rg rax, load_eq (Env.base_eq h5) (addk _ (show 8 + 32 = 40 from rfl)) hPA.listsLen]; rfl
  · rw [rg rbp, hp0 h2]; rfl
  · rw [rg r14, hp0 h3]; rfl
  · refine hfr.mono (fun p hp ↦ .inl ?_) fun _ h ↦ h.elim
    rcases hp with hp | hp
    · exact ⟨(cE).frameReg, List.mem_cons_self, hp⟩
    · exact ⟨(reg m .rcx, runBytes), by simp [Ctx.fixedRegs, entryCtx, Ctx.ra], hp⟩
  · intro b
    have ht : tableNew tb tb = [] := by cases tb <;> rfl
    change b ∈ σ.live ↔ (b ∈ σ.live ∧ b ∉ bl) ∨ b ∈ (entryLS σ x es tb hm0 hs ent hc pcs rh hk).blocks ++ [] ++ tableNew tb tb
    rw [ht, List.append_nil, List.append_nil, ← hbl]
    constructor
    · intro hb; by_cases h : b ∈ bl
      · exact .inr h
      · exact .inl ⟨hb, h⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · exact (P.live b hb).1
  · intro b hb
    have ht : tableNew tb tb = [] := by cases tb <;> rfl
    change b ∈ (entryLS σ x es tb hm0 hs ent hc pcs rh hk).blocks ++ [] ++ tableNew tb tb at hb
    rw [ht, List.append_nil, List.append_nil, ← hbl] at hb
    exact .inl hb

end

end WalkMemPre

end

/-! ## The prologue -/

public section

/-- **`Pieces.entry`**: from `WalkMemPre` at the entry, the prologue reaches the loop's head in
`LoopInv`, the step limit `max(steps, MAX_STEPS)`. -/
theorem entry_goes [Host] {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (hbaby : BabyBlocksPos) {σ plan prog x es stop bl tb m} (hin : WalkIn stop x) (P : WalkMemPre K rt S σ plan prog x es stop bl tb m) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ (ph : PlanHdr) (s : LS), st.pc = Host.addrOf (k + 126) ∧ (s.mem, s.r, s.ks) = x ∧
      LoopInv (entryCtx K rt S m plan prog ph stop) ⟨σ, x, es, bl, tb⟩ (stepLimit x.2.1.steps) s st.data) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨ph, hsh, hprog⟩ := P.shared
  obtain ⟨hm0, hs, ent, hc, pcs, rh, hk, hM, hR, hE, h240, hrs, hla, hH, hbl, hform⟩ := P.objs
  have O : EntryObjs K m (entryLS σ x es tb hm0 hs ent hc pcs rh hk) :=
    ⟨hM, hR, hE, hrs, hform, hla, h240, hH⟩
  have hwf := P.env_wf (ph := ph) hsh
  have hpc0 : (⟨m, Host.addrOf k⟩ : MachineState).pc = Host.addrOf (k + 0) := rfl
  refine walk_then hpl wEntry hwf (by constructor <;> trivial) hpc0 (WalkMemPre.entry_match (rt := rt) (S := S) (stop := stop) hsh)
    (by
      refine ⟨fun st' hl ↦ ?_, trivial⟩
      obtain ⟨hm', -, hpc'⟩ := hl
      exact .done _ ⟨ph, _, hpc', rfl, P.leaf_inv hin hbaby hsh hprog O hbl hm'⟩)

/-- **`Pieces.entry`**. -/
theorem entry_piece [Host] {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (hbaby : BabyBlocksPos) : EntryOk K rt S k := fun _ _ _ _ _ _ _ _ _ hin P ↦
  (entry_goes hpl hbaby hin P).mono fun _ ⟨_, _, hpc, hx, hI⟩ ↦ .inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpc, _, hI, congrArg (·.2.1.steps) hx⟩

end

#guard_axioms entry_piece

end ProverX64V3Clmul.Execute.WalkMem
