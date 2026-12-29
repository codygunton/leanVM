module

public import ProverAsm.Layout.FillJob.Keccak.Head

/-!
# `KECCAK`'s fill's trampoline: the block closure's piece

`block_pre`: at the piece's start (`c82`), `FillBlockPre` holds, with the frame at RSP, the callees'
stack `Sb`. `block_step`: by `KeccakBlockIn`, the piece
reaches its end (`c2481`) with block `t` in the buffer, or a stop entry.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- At the piece's end (`c2481`): the head's facts, the task's ghosts, block `t` in the buffer. -/
def P2481 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ph x g d ∧ RowsG x g ∧ BufAt d.dmem (bufA x) (blockOut .keccak x.a (g 26).toNat)

end

section
variable [Host] {k : Nat} {x : Ctx}

theorem Ok.frAdd (hx : Ok x) {o : Nat} (ho : o + 8 < 51496) :
    x.fr - 8#64 + BitVec.ofNat 64 (o + 8) = x.fr + BitVec.ofNat 64 o := by
  have := hx.frTop
  apply BitVec.eq_of_toNat_eq
  rw [hx.frOff ho, ProverAsm.Witness.X64.Tramp.toNat_add_ofNat_of (by omega)]
  omega

/-- **A word of a cut's frame** as a slot of RSP's frame. -/
theorem slot_of (hx : Ok x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH c P g st)
    (hrs : c.rs = rsH) (f20 : FrameG x g) (hrsp : rspOf st.data = x.fr) {w : Write} (hw : w ∈ c.words)
    (h4 : w.r = 4) (hn : w.n = 8) (ho : w.off < 51488) (h8 : 8 ≤ w.off) :
    slotAt st.data (w.off - 8) (w.v.eval (c.envAt k g st.data)).toNat := by
  have : WordAt st.data.dmem ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8
      (w.v.eval (c.envAt k g st.data)).toNat :=
    ProverAsm.Witness.X64.Tramp.Run.wordAt_of_known fun i hi ↦ hA.m.known w hw i (hn ▸ hi)
  rw [h4, (base_rsH (k := k) (g := g) (d := st.data) hrs).1, f20,
    show w.off = (w.off - 8) + 8 by omega, hx.frAdd (by omega)] at this
  unfold slotAt
  rw [hrsp]
  exact this

omit [Host] in
theorem toNat_ofNat_of {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The frame from RSP, within the frame's region. -/
theorem Ok.frameAt (hx : Ok x) {p : BitVec 64} (h : InRange x.fr frameSize p) :
    ∃ i < 51496, p = x.fr - 8#64 + BitVec.ofNat 64 i ∧ 8 ≤ i := by
  have := hx.frTop
  obtain ⟨j, hj, rfl⟩ := eq_add_off h
  refine ⟨j + 8, by unfold frameSize at hj; omega, ?_, by omega⟩
  rw [hx.frAdd (by unfold frameSize at hj; omega)]

/-- **The GOT slots at the piece**: the claim's stack and the windows, all the claim writes, are off them. -/
theorem Ok.gotAt (hx : Ok x) {m : MachineData} (hc : MemC x m.dmem)
    (hs : ∀ p, BlockStk x.Sb frameSize m p → scratchRet x.m0 x.S p) : GotAt x.Sb m := by
  have off : ∀ p, x.Own p → ¬ CallGot p := fun p h ⟨l, hl, hin⟩ ↦ by
    have hl' : l ∈ runtimeSyms := (by decide : ∀ l ∈ ["memcpy", "memmove", "memset", "bcmp"], l ∈ runtimeSyms) l hl
    obtain ⟨i, hi, rfl⟩ := eq_add_off hin
    have hself := ProverAsm.Witness.X64.Tramp.inRange_one.mpr (rfl : gotAddr l + BitVec.ofNat 64 i = _)
    exact h.elim (fun h ↦ hx.got.2 _ h _ hl' i hi hself) fun h ↦
      hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ h _ hl' i hi hself
  refine ⟨fun l hl ↦ ?_, fun q h ↦ off q (.inl (hs q h))⟩
  have h1 : l ∈ runtimeSyms := (by decide : ∀ l ∈ ["memset", "memcpy"], l ∈ runtimeSyms) l hl
  have h2 := (by decide : ∀ l ∈ ["memset", "memcpy"], l ∈ ["memcpy", "memmove", "memset", "bcmp"]) l hl
  exact ⟨(hx.got.1 l h1).1.of_agree fun i hi ↦ hc _ fun h ↦ off _ h ⟨l, h2, inRange_off _ hi⟩, (hx.got.1 l h1).2⟩

/-- **The piece's precondition** at `c82`. -/
theorem block_pre (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c82 (P82 x) g st) :
    rspOf st.data = x.fr ∧
      FillBlockPre x.Sb frameSize bufOff .keccak (fun y a t m ↦ FrameAt y a t m ∧ GotAt x.Sb m) x.y x.a x.tb
        (g 26).toNat st.data := by
  obtain ⟨⟨⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, hc, hdone, hdf⟩, ⟨r32, r33, r34⟩, hbuf⟩, h35⟩ := hA.p
  have h17 := g17_of hA
  let env := c82.envAt k g st.data
  obtain ⟨b4, -, -, r4, r0⟩ := base_rsH (k := k) (g := g) (d := st.data) (c := c82) rfl
  have hd : ∀ a, InLim env c82.dirty a → scratchRet x.m0 x.S a := fun a h ↦
    (dirtyH hx (c := c82) rfl f20 h17 (fun q hq ↦ by
      simp only [c82, base, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨rfl, le_rfl⟩) h).1
  have hft := hx.frTop
  have hfr := hx.fr_toNat
  have hrsp : rspOf st.data = x.fr := by
    rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 4 8) (by decide)]
    show env.base 4 + BitVec.ofInt 64 8 = _
    rw [b4, f20]
    exact BitVec.sub_add_cancel _ _
  have hR : ∀ r v, c82.S.reg r = some v → reg st.data r = v.eval env := fun r v h ↦ hA.m.regs r v h
  have hh : x.a.height < 2 ^ 64 := hx.inv.1.2.2.2.2.2.1.1
  have hn : fillRows .keccak x.a.trace < 2 ^ 64 := hx.inv.1.2.2.2.2.2.2.1.1
  have t26 : 32 * (g 26).toNat < x.a.height := hx.task_lt ht.2.1
  have hk0 : Kept x.m0.dmem st.data.dmem := hA.kept
  -- the claim's stack around RSP
  have hlo := hx.lo_toNat
  have hfr0 := hx.frameNoWrap
  have stk : ∀ p, scratchRet st.data x.Sb p ∨ InRange x.fr frameSize p → scratchRet x.m0 x.S p := by
    rintro p (h | h)
    · simp only [scratchRet, InRange, hrsp] at h
      have e : (x.fr - BitVec.ofNat 64 x.Sb).toNat = x.fr.toNat - x.Sb := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
      rw [BitVec.toNat_sub, e] at h
      have := p.isLt
      refine hx.stackOf ?_ ?_ <;> simp only [Ctx.rsp0] at * <;> omega
    · obtain ⟨i, hi, rfl, -⟩ := hx.frameAt h
      exact (hx.frameByte hi).2.1
  have stkM : ∀ p, scratchRet x.m0 x.S p → (st.data.dmem.get? p).isSome := fun p h ↦
    hk0 _ (isSome_of_not_unm (hx.stackOff h).1)
  -- the job's bytes are as at the entry
  have hinv : FillInv32 .keccak x.y x.a x.tb st.data.dmem :=
    fillInv_transfer hx.inv (fun p hp ↦ hc p (hp.elim hx.readsOwn hx.tbOff)) fun p hp ↦ hk0 _ (hx.colMapped hp)
  -- the slots
  have sl : ∀ w ∈ c82.words, w.r = 4 → w.n = 8 → w.off < 51488 → 8 ≤ w.off →
      slotAt st.data (w.off - 8) (w.v.eval env).toNat := fun w hw h4 hn h1 h2 ↦
    slot_of hx hA rfl f20 hrsp hw h4 hn h1 h2
  obtain ⟨-, tlt, t27, t28, t29, -, -⟩ := ht
  have e32 : (BitVec.ofNat 64 (32 * (g 26).toNat)).toNat = 32 * (g 26).toNat := toNat_ofNat_of (by omega)
  refine ⟨hrsp, ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hx.gotAt hc fun p h ↦ stk p (by rwa [BlockStk, hrsp] at h)⟩, hinv, ?_, ?_, ?_, hdf,
    fun p hp hJ ↦ hx.noJ p (stk p (by rwa [hrsp] at hp)) hJ, ?_, ?_, ?_⟩⟩
  · rw [hrsp]; exact hfr.1
  · rw [hR .rbx (.var 26) (by decide)]; rfl
  · rw [hR .r15 (.var 34) (by decide)]; show (g 34).toNat = _; rw [r34, e32]; rfl
  · rw [hR .r12 (.var 32) (by decide)]; show (g 32).toNat = _; rw [r32, toNat_ofNat_of hh]
  · rw [hR .r13 (.lit 32) (by decide)]; rfl
  · rw [hR .r14 (.var 33) (by decide)]; exact r33
  · rw [hR .rdx (.var 35) (by decide), hR .rcx (.var 35) (by decide)]
  · rw [hR .rcx (.var 35) (by decide)]; show (g 35).toNat = _; rw [h35, toNat_ofNat_of hn]
  · have := sl ⟨4, 32, 8, .var 27⟩ (by decide) rfl rfl (by decide) (by decide)
    simp only at this
    rw [show (Sym.var 27).eval env = g 27 from rfl, t27, e32] at this
    exact this
  · have := sl ⟨4, 320, 8, .var 28⟩ (by decide) rfl rfl (by decide) (by decide)
    simp only at this
    rw [show (Sym.var 28).eval env = g 28 from rfl, t28, BitVec.toNat_sub, e32] at this
    unfold runRows
    simpa using this
  · have := sl ⟨4, 336, 8, .var 29⟩ (by decide) rfl rfl (by decide) (by decide)
    simp only at this
    rw [show (Sym.var 29).eval env = g 29 from rfl, t29, BitVec.toNat_ofNat] at this
    unfold runRows
    rw [show 8 * 32 * (g 26).toNat = 256 * (g 26).toNat by omega]
    exact this
  · have := sl t32Word (by decide) rfl rfl (by decide) (by decide)
    simp only [t32Word] at this
    rw [show (Sym.var 34).eval env = g 34 from rfl, r34, e32] at this
    exact this
  · have := sl ⟨4, 952, 8, .var 24⟩ (by decide) rfl rfl (by decide) (by decide)
    simp only at this
    rw [show (Sym.var 24).eval env = g 24 from rfl, f24] at this
    exact this
  · intro j hj
    have hw : ∀ j < 4, ⟨4, 2920 + 8 * j, 8, .lit mask3W⟩ ∈ c82.words := by decide
    have := sl _ (hw j hj) rfl rfl (by simp only; omega) (by simp only; omega)
    simp only at this
    rw [show 2920 + 8 * j - 8 = 2912 + 8 * j by omega] at this
    exact this
  · rw [hrsp]
    exact hbuf
  · unfold runRows; omega
  · refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · rw [hrsp]; simp only [Ctx.rsp0] at *; omega
    · rw [hrsp]; omega
    · refine stkM _ (stk _ (.inl ?_))
      simp only [scratchRet, InRange]
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  · rw [hrsp]; intro i hi; exact stkM _ (stk _ (.inr (inRange_off _ hi)))
  · rw [hrsp]; unfold NoWrap frameSize; omega
  · rw [hrsp]; omega

/-- **The block's piece**, by `KeccakBlockIn`: from `c82` to `c2481` with block `t` in the
buffer, or a stop entry. -/
theorem block_step (hp : Placed code k) (hx : Ok x) (hspec : KeccakBlockIn x.rt x.Sb)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH c82 (P82 x) g st) :
    Eventually x.tr
      (fun st' ↦ At2 k x.m0 48 x.Out NoH c2481 (P2481 x) g st' ∨ x.Stp st') st := by
  obtain ⟨hrsp, hpre⟩ := block_pre hx hA
  have hk0 : Kept x.m0.dmem st.data.dmem := hA.kept
  have est : st = ⟨st.data, Host.addrOf (k + FillPieces.keccakHd)⟩ := by
    obtain ⟨d, pc⟩ := st
    have := hA.pc
    simp only at this
    rw [this]
    rfl
  have hret : ∀ p, BlockStk x.Sb frameSize st.data p → scratchRet x.m0 x.S p := fun p h ↦ by
    have hft := hx.frTop; have hfr := hx.fr_toNat; have hlo := hx.lo_toNat
    rcases h with h | h
    · simp only [scratchRet, InRange, hrsp] at h
      have e : (x.fr - BitVec.ofNat 64 x.Sb).toNat = x.fr.toNat - x.Sb := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
      rw [BitVec.toNat_sub, e] at h
      have := p.isLt
      refine hx.stackOf ?_ ?_ <;> simp only [Ctx.rsp0] at * <;> omega
    · rw [hrsp] at h
      obtain ⟨i, hi, rfl, -⟩ := hx.frameAt h
      exact (hx.frameByte hi).2.1
  rw [est]
  refine (Eventually.of_imp (fun s P h ↦ runStepIn_mono
    (fun p h ↦ h.imp_right fun h ↦ .inr (hret p h)) (fun p h ↦ .inr (hret p h)) h)
    (hspec k hp x.y x.a x.tb (g 26).toNat st.data x.Stp hx.stops hpre)).monoR fun st' h ↦
    h.elim (fun ⟨hpc', hpost⟩ ↦ .inl ?_) .inr
  obtain ⟨hrsp', hdf', hkept, hbuf', hkeep, hregs', hso⟩ := hpost
  obtain ⟨⟨⟨fB, ft, -, hdone, -⟩, hrows, -⟩, -⟩ := hA.p
  obtain ⟨f20, f21, f22, f23, f24, f25⟩ := fB
  have hft := hx.frTop
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  let d := st.data
  have hrspd : rspOf d = x.fr := hrsp
  let env := c82.envAt k g d
  -- the bytes the piece may write, but the frame's live slots
  let KeepB : BitVec 64 → Prop := fun p ↦ ∃ o ∈ keep, ∃ i < o.2, p = x.fr + BitVec.ofNat 64 (o.1 + i)
  let W0 : BitVec 64 → Prop := fun p ↦ scratch d x.Sb p ∨ InRange (rspOf d) frameSize p
  let W : BitVec 64 → Prop := fun p ↦ W0 p ∧ ¬ KeepB p
  have stk : ∀ p, scratch d x.Sb p ∨ InRange (rspOf d) frameSize p → scratchRet x.m0 x.S p := by
    rintro p (h | h)
    · simp only [scratch, InRange] at h
      rw [hrspd] at h
      have e : (x.fr - BitVec.ofNat 64 x.Sb).toNat = x.fr.toNat - x.Sb := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
      rw [BitVec.toNat_sub, e] at h
      have := p.isLt
      refine hx.stackOf ?_ ?_ <;> simp only [Ctx.rsp0] at * <;> omega
    · rw [hrspd] at h
      obtain ⟨i, hi, rfl, -⟩ := hx.frameAt h
      exact (hx.frameByte hi).2.1
  have notW_out : ∀ p, ¬ scratchRet x.m0 x.S p → ¬ W p := fun p hs h ↦ hs (stk p h.1)
  have hframe : SameOutside d.dmem st'.data.dmem W := fun p hp ↦ by
    by_cases hkb : KeepB p
    · obtain ⟨o, ho, i, hi, rfl⟩ := hkb
      have := hkeep o ho i hi
      rw [hrsp] at this
      exact this
    · exact hso p fun h ↦ hp ⟨h, hkb⟩
  have keepB : ∀ o ∈ keep, ∀ j, o.1 + 8 ≤ j → j < o.1 + 8 + o.2 →
      ¬ W (x.fr - 8#64 + BitVec.ofNat 64 j) := fun o ho j h1 h2 ⟨_, h⟩ ↦ by
    have hb : o.1 + o.2 ≤ 2944 := by
      simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine h ⟨o, ho, j - 8 - o.1, by omega, ?_⟩
    rw [show j = (o.1 + (j - 8 - o.1)) + 8 by omega, hx.frAdd (by omega)]
    congr 2
    omega
  have notW_push : ∀ j < 56, ¬ W (x.rsp0 - 48#64 + BitVec.ofNat 64 j) := fun j hj ↦ by
    obtain ⟨e, -, -⟩ := hx.pushByte hj
    rintro ⟨h | h, -⟩
    · simp only [scratch, InRange] at h
      have eS : (x.fr - BitVec.ofNat 64 x.Sb).toNat = x.fr.toNat - x.Sb := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
      rw [hrspd, BitVec.toNat_sub, e, eS] at h
      simp only [Ctx.rsp0] at *
      omega
    · simp only [InRange] at h
      rw [hrspd, BitVec.toNat_sub, e] at h
      unfold frameSize at h
      simp only [Ctx.rsp0] at *
      omega
  obtain ⟨b4, -, -, r4, -⟩ := base_rsH (k := k) (g := g) (d := d) (c := c82) rfl
  have e20 : (g 20).toNat = x.fr.toNat - 8 := by
    have h0 := hx.frOff (o := 0) (by decide)
    rw [BitVec.add_zero] at h0
    unfold FrameG at f20
    rw [f20, h0]
    rfl
  have b0 : env.base 0 = x.rsp0 - 48#64 := by
    obtain ⟨-, -, -, -, r0⟩ := base_rsH (k := k) (g := g) (d := d) (c := c82) rfl
    show (env.regions[0]?.map (·.1)).getD 0 = _
    rw [r0]
    exact g17_of hA
  have b2 : env.base 2 = gotAddr "memcpy" := hA.m.labels (gotLabel "memcpy") 2 rfl
  have b3 : env.base 3 = (Kraken.label! cpiL).toBitVec := hA.m.labels cpiL 3 rfl
  refine At2.ofPiece (B := c2481) (H' := NoH) (P' := P2481 x) (W := W) hA ?_ rfl rfl rfl
    (fun q hq ↦ hq) (fun _ h ↦ h) hkept hframe (fun a ha ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ ?_)
    (fun p hp ↦ by
      simp only [c2481, base, labs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl) (fun q hq ↦ ?_) (fun q hq ↦ ?_) rfl ?_
  · rw [hpc']; rfl
  · -- the writes: the callees' stack, the frame
    obtain ⟨h | h, -⟩ := ha
    · simp only [scratch, InRange] at h
      rw [hrspd] at h
      have e : (x.fr - BitVec.ofNat 64 x.Sb).toNat = x.fr.toNat - x.Sb := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
      rw [BitVec.toNat_sub, e] at h
      have := a.isLt
      by_cases h8 : x.fr.toNat - 8 ≤ a.toNat
      · refine .inl ⟨(4, 0, 51496), by decide, g 20, 51496, r4, ?_, ?_⟩ <;> dsimp only <;> rw [e20] <;> omega
      · refine .inr (.inr (.inl (.inl ?_)))
        unfold InRange
        have e1 : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
          simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
        rw [e1, BitVec.toNat_sub]
        simp only [Ctx.rsp0, Ctx.lo] at *
        omega
    · rw [hrspd] at h
      obtain ⟨i, hi, rfl, -⟩ := hx.frameAt h
      refine .inl ⟨(4, 0, 51496), by decide, g 20, 51496, r4, ?_, ?_⟩ <;> dsimp only <;>
        rw [hx.frOff hi, e20] <;> omega
  · -- the registers
    simp only [c2481, base, pieceRegs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf st'.data = _
      rw [hrsp']
      exact hA.m.regs .rsp _ rfl
    · exact (hregs' .rbp (by simp [regs])).trans (hA.m.regs .rbp _ rfl)
    · exact (hregs' .rbx (by simp [regs])).trans (hA.m.regs .rbx _ rfl)
    · exact (hregs' .r12 (by simp [regs])).trans (hA.m.regs .r12 _ rfl)
    · exact (hregs' .r13 (by simp [regs])).trans (hA.m.regs .r13 _ rfl)
    · exact (hregs' .r14 (by simp [regs])).trans (hA.m.regs .r14 _ rfl)
  · -- the words
    refine ⟨hw, ?_⟩
    simp only [c2481, base, savedWords, labWords, envWords, taskWords, t32Word,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, fun i hi ↦ ?_⟩ <;> dsimp only at hi ⊢
    any_goals (rw [b0]; exact notW_push _ (by omega))
    · rw [b2, Nat.zero_add]
      exact notW_out _ (hx.gotByte hi).2.1
    · rw [b3, Nat.zero_add]
      exact notW_out _ (hx.maskByte hi).2.1
    all_goals rw [b4, f20]
    · exact keepB (976, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (968, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (960, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (952, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (944, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (656, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (2912, 32) (by decide) _ (by omega) (by omega)
    · exact keepB (2912, 32) (by decide) _ (by omega) (by omega)
    · exact keepB (2912, 32) (by decide) _ (by omega) (by omega)
    · exact keepB (2912, 32) (by decide) _ (by omega) (by omega)
    · exact keepB (24, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (312, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (328, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (640, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (648, 8) (by decide) _ (by omega) (by omega)
    · exact keepB (664, 8) (by decide) _ (by omega) (by omega)
  · simp only [c2481, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl
  · simp only [c2481, base, List.mem_singleton] at hq
    subst hq
    exact alignAt_ok (o := 8) hx (show g 20 = _ from f20) (by decide) (by decide)
  · -- the facts at the piece's end
    refine ⟨hA.p.1.1.frame hx hframe (fun a h ↦ stk a h.1) hdf', hrows, ?_⟩
    · rw [hrspd] at hbuf'
      exact hbuf'

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
