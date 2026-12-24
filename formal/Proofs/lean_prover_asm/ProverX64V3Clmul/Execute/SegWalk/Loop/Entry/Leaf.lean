module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Env

/-!
# `walk::<Segment>`'s prologue: the machine at its leaf (x86-64)

At the prologue's leaf (`wEntry.S0`, matched at `m'`) memory is the entry's but for the frame and
the run's first `248` bytes (`Opened.leaf_agree`); the frame holds the fixed locals (`leaf_slots`),
`fp`, `next_free`, the step count and the rows' headers copied from the run (`leaf_rows`); the run
its placeholders (`leaf_places`); RSP is `R`, EBP the pc, EAX `fp`, R10 the segment, R15 `free`'s
address (`leaf_regs`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Segments (SegOut)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.Ends (writesWords)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

public section

/-! ## A word a leaf wrote -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}

/-- **A word a leaf wrote**, its value given. -/
theorem leaf_word (hm : Match env S m') {ws : List (Nat × Nat × Nat × Sym)}
    (hws : writesWords S.mem ws = true) {r o k : Nat} {v : Sym} (hq : (r, o, k, v) ∈ ws)
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + k ≤ sz) {val : Nat}
    (hv : (v.eval env).toNat % 256 ^ k = val) : WordAt m'.dmem (b + BitVec.ofNat 64 o) k val :=
  hv ▸ ProverX64V3Clmul.Execute.Ends.Match.word_written hm hws hq hb hle

omit [Kraken.Labels] in
theorem pow_le64 {k : Nat} (hk : k ≤ 8) : 256 ^ k ≤ 2 ^ 64 := by
  rw [show (2 : Nat) ^ 64 = 256 ^ 8 from rfl]; exact Nat.pow_le_pow_right (by decide) hk

/-- A load's value, from a word at its address. -/
theorem eval_load {r o k val : Nat} {b : BitVec 64} (hb : env.base r = b)
    (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) k val) (hk : k ≤ 8) :
    ((Sym.load r o k).eval env).toNat % 256 ^ k = val := by
  have hlt := LoopEnv.lt_of_wordAt h
  show (env.load r o k).toNat % 256 ^ k = val
  rw [LoopEnv.load_of_wordAt hb h, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := val) (b := 2 ^ 64) (by have := pow_le64 hk; omega), Nat.mod_eq_of_lt hlt]

omit [Kraken.Labels] in
/-- A 64-bit value's word. -/
theorem eval_word8 (x : BitVec 64) : x.toNat % 256 ^ 8 = x.toNat :=
  Nat.mod_eq_of_lt x.isLt

end

/-! ## The leaf -/

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) (hS : walkFrame + 8 ≤ S)
  {m' : MachineData} (hm : Match (E.env rt stop) wEntry.S0 m')

/-- Off the entry's stack and the run: what the prologue does not write. -/
@[expose] def EOff (m : MachineData) (S : Nat) (p : BitVec 64) : Prop :=
  ¬ scratchRet m S p ∧ ¬ InRange (reg m .rcx) runBytes p

include P hS hm in
/-- **The leaf's memory**: kept, and the entry's off the frame and the run. -/
theorem Opened.leaf_agree :
    Kept m.dmem m'.dmem ∧ ∀ p, EOff m S p → m'.dmem.get? p = m.dmem.get? p := by
  have hwf := E.env_wf (rt := rt) (stop := stop) P hS
  obtain ⟨h0, -, h2, -⟩ := E.env_regions (rt := rt) (stop := stop)
  have hs := hm.sameOutside_within hwf entry_regs.2.2.2.2.2
  refine ⟨hm.kept_ro hwf, fun p ⟨hsc, hr⟩ ↦ hs p ?_⟩
  rintro ⟨q, hq, b, sz, hb, hlo, hhi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · dsimp only at hb hlo hhi
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hnw := E.frame_noWrap (rt := rt) (stop := stop) P hS
    unfold NoWrap at hnw
    exact hsc (E.frame_scratch P hS (by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
      simp only [frameReg, frameRegBytes] at hnw ⊢; omega))
  · dsimp only at hb hlo hhi
    rw [h2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hnw := (pre_objs_disj P).1 (reg m .rcx, runBytes) (by simp)
    unfold NoWrap at hnw
    exact hr (by rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]; simp only [runBytes] at hnw ⊢; omega)

include hm in
/-- **A frame slot the leaf wrote** (a slot `o` at region `0`'s `o + 8`). -/
theorem Opened.leaf_slot {ws : List (Nat × Nat × Nat × Sym)} (hws : writesWords wEntry.S0.mem ws = true)
    {o k : Nat} {v : Sym} (hq : (0, o + 8, k, v) ∈ ws) (hle : o + 8 + k ≤ frameRegBytes) {val : Nat}
    (hv : (v.eval (E.env rt stop)).toNat % 256 ^ k = val) :
    WordAt m'.dmem ((E.c rt stop).slot o) k val := by
  have := leaf_word hm hws hq (E.env_regions (rt := rt) (stop := stop)).1 hle hv
  rwa [(E.c rt stop).slot_eq] at this

include hm in
/-- **A run word the leaf wrote** (region `2`). -/
theorem Opened.leaf_run {ws : List (Nat × Nat × Nat × Sym)} (hws : writesWords wEntry.S0.mem ws = true)
    {o k : Nat} {v : Sym} (hq : (2, o, k, v) ∈ ws) (hle : o + k ≤ runBytes) {val : Nat}
    (hv : (v.eval (E.env rt stop)).toNat % 256 ^ k = val) :
    WordAt m'.dmem (reg m .rcx + BitVec.ofNat 64 o) k val :=
  leaf_word hm hws hq (E.env_regions (rt := rt) (stop := stop)).2.2.1 hle hv

/-- A load from the run (region `2`). -/
theorem Opened.eval_run {o k val : Nat} (h : WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 o) k val)
    (hk : k ≤ 8) : ((Sym.load 2 o k).eval (E.env rt stop)).toNat % 256 ^ k = val :=
  eval_load (Env.base_eq (E.env_regions (rt := rt) (stop := stop)).2.2.1) h hk

/-- A load from the plan's words (region `5`, from the plan's word `8`). -/
theorem Opened.eval_plan {o k val : Nat}
    (h : WordAt m.dmem (reg m .rsi + BitVec.ofNat 64 (8 + o)) k val) (hk : k ≤ 8) :
    ((Sym.load 5 o k).eval (E.env rt stop)).toNat % 256 ^ k = val := by
  refine eval_load (Env.base_eq (E.env_regions (rt := rt) (stop := stop)).2.2.2.2.2.1) ?_ hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h

/-- A load from the stop (region `6`). -/
theorem Opened.eval_stop {o k val : Nat} (h : WordAt m.dmem (reg m .r9 + BitVec.ofNat 64 o) k val)
    (hk : k ≤ 8) : ((Sym.load 6 o k).eval (E.env rt stop)).toNat % 256 ^ k = val :=
  eval_load (Env.base_eq (E.env_regions (rt := rt) (stop := stop)).2.2.2.2.2.2.1) h hk

/-- A pointer into region `j`, as a word. -/
theorem Opened.eval_ptr8 {j : Nat} {b : BitVec 64} {sz : Nat}
    (hj : (E.env rt stop).regions[j]? = some (b, sz)) (o : Nat) :
    ((Sym.ptr j (o : Int)).eval (E.env rt stop)).toNat % 256 ^ 8 = (b + BitVec.ofNat 64 o).toNat := by
  rw [E.env_ptr hj o, eval_word8]

theorem eval_lit {env : Env} {v k : Nat} (hv : v < 256 ^ k) (hk : k ≤ 8) :
    ((Sym.lit v).eval env).toNat % 256 ^ k = v := by
  show (BitVec.ofNat 64 v).toNat % 256 ^ k = v
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := v) (b := 2 ^ 64) (by have := pow_le64 hk; omega),
    Nat.mod_eq_of_lt hv]

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
