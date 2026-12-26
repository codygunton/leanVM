module

public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverAsm.Commit.X64.Mem
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# `segments::run` by its cuts (x86-64): `Sofar` across a `free`

A cut of `segments::run` frees a block of its own (`b ∈ lv`, not one of the caller's `bl0`): the
call is made from RSP `R - 8` (the return address at `R - 8`), with `S + walkFrame` bytes of stack
below it, all of them inside the call's scratch (`S + segRunFrame` below the entry's RSP).

- `Sofar.free`: `Sofar` after a run that wrote only the scratch stack and gave the runtime `b`
  (a `Frame`), the live blocks `σ.live.erase b`, the hole left alone;
- `Sofar.free_call`: a leaf that calls `free` on `b` from RSP `R - 8` returns to `R` with `Sofar`
  for the runtime's new state and the blocks `lv'` (`lv` without `b`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_post Frame.of_writes Frame.trans Frame.mono
  Frame.congr Frame.get_eq isNone_of_kept not_isNone_of_isSome apart_of_pairwise)
open ProverAsm.Commit.X64 (InRange.exists inRange_sub not_inRange_of_apart' Apart.symm
  toNat_sub_ofNat)

public section

/-! ## Live blocks -/

/-- A block of positive size is not apart from itself. -/
theorem not_apart_self {x : Region} (hx : 0 < x.2) : ¬ Apart x.1 x.2 x.1 x.2 := by
  unfold Apart; omega

/-- The live blocks are distinct: they are pairwise apart and not empty. -/
theorem nodup_live {σ : RtState} {d : DataMem} (h : LiveApart σ d) : σ.live.Nodup :=
  h.2.1.imp_of_mem fun hx _ hxy heq ↦ by
    subst heq
    exact not_apart_self (h.2.2 _ hx).2.2.2.2.1 hxy

/-! ## `TABLE` -/

section
variable [Kraken.Labels] {σ σ' : RtState} {d : DataMem} {tb : Option GPowHdr}

/-- `TABLE`'s blocks, once built: live, data memory, not wrapping. -/
theorem tableBlocks_live {hb : GPowHdr} (h : DlogTableAt σ d (some hb)) :
    BlocksLive σ d (hb.blocks ProverAsm.Model.Hints.babyTable) := by
  obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := h
  exact hbl

/-- `TABLE` with the runtime in a later state: its bytes not the runtime's, its blocks live. -/
theorem DlogTableAt.swap (h : DlogTableAt σ d tb) (hno : NotOwned σ' [(addrOf tableLabel, tableBytes)])
    (hlive : ∀ g, tb = some g → ∀ b ∈ g.blocks ProverAsm.Model.Hints.babyTable, b ∈ σ'.live) :
    DlogTableAt σ' d tb := by
  obtain ⟨hmap, hnw, -, hgot, hw⟩ := h
  refine ⟨hmap, hnw, hno, hgot, ?_⟩
  cases tb with
  | none => exact hw
  | some g =>
    obtain ⟨hw0, hg, hgi, hbl, hdj⟩ := hw
    exact ⟨hw0, hg, hgi, fun b hb ↦ ⟨hlive g rfl b hb, (hbl b hb).2⟩, hdj⟩

end

/-! ## `Sofar` across a `free` -/

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' : List Region} {tb : Option GPowHdr}
  {d d' : DataMem} {b : Region}

omit [Host] in
/-- `n` bytes below `x` and the 8 at `x`, not wrapping. -/
theorem noWrap_below {x : BitVec 64} {n : Nat} (h1 : n ≤ x.toNat) (h2 : NoWrap x 8) :
    NoWrap (x - BitVec.ofNat 64 n) (n + 8) := by
  unfold NoWrap at h2 ⊢
  rw [toNat_sub_ofNat h1]
  omega

/-- The entry's RSP above the call's stack, the return address below `2 ^ 64`. -/
theorem Sofar.stk (h : Sofar c σ lv tb d) :
    c.S + segRunFrame ≤ (rspOf c.m0).toNat ∧ NoWrap (rspOf c.m0) 8 := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h.rtPre
  exact ⟨h1, h2⟩

/-- The stack below the entry's RSP: `S + segRunFrame` bytes and the return address, not
wrapping. -/
theorem Sofar.stack_noWrap (h : Sofar c σ lv tb d) :
    NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
  obtain ⟨h1, h2⟩ := h.stk
  exact noWrap_below h1 h2

/-! ## The stack below the body

`R` is `2440` below the entry's RSP; a call from the body is made at RSP `R - 8`, with
`S + walkFrame` bytes of stack below it: down to `sb`, the bottom of the entry's scratch stack
(`S + segRunFrame` bytes, `segRunFrame = 2448 + walkFrame`). -/

/-- The bottom of the entry's scratch stack. -/
abbrev Ctx.sb (c : Ctx) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)

/-- **A call's own stack** from the body: `S + walkFrame` bytes below `R - 8` and the return
address's 8 bytes at `R - 8`. -/
def Ctx.callStk (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64 - BitVec.ofNat 64 (c.S + WalkMem.walkFrame)) (c.S + WalkMem.walkFrame + 8) p

omit [Host] in
theorem segRunFrame_eq : segRunFrame = 2448 + WalkMem.walkFrame := rfl

/-- `R - 8`, the return address's slot of a call from the body: `2448` below the entry's RSP. -/
theorem Ctx.R_sub8 (c : Ctx) : c.R - 8#64 = rspOf c.m0 - BitVec.ofNat 64 2448 := by
  rw [Ctx.R, BitVec.sub_sub]
  rfl

/-- A call's stack starts at the bottom of the entry's scratch stack. -/
theorem Ctx.callStk_base (c : Ctx) :
    c.R - 8#64 - BitVec.ofNat 64 (c.S + WalkMem.walkFrame) = c.sb := by
  rw [c.R_sub8, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_left_comm, ← segRunFrame_eq]

/-- The places, as numbers. -/
theorem Sofar.toNats (h : Sofar c σ lv tb d) :
    c.sb.toNat = (rspOf c.m0).toNat - (c.S + segRunFrame) ∧
    (c.R - 8#64).toNat = (rspOf c.m0).toNat - 2448 ∧ c.R.toNat = (rspOf c.m0).toNat - 2440 ∧
    c.S + segRunFrame ≤ (rspOf c.m0).toNat ∧ NoWrap (rspOf c.m0) 8 := by
  obtain ⟨h1, h2⟩ := h.stk
  have hn := segRunFrame_eq
  refine ⟨toNat_sub_ofNat h1, ?_, toNat_sub_ofNat (by omega), h1, h2⟩
  rw [c.R_sub8]
  exact toNat_sub_ofNat (by omega)

/-- A call's own stack is the body's scratch stack. -/
theorem Ctx.call_scratch (c : Ctx) {p : BitVec 64} (hp : c.callStk p) :
    scratch c.m0 (c.S + segRunFrame) p := by
  unfold Ctx.callStk at hp
  rw [c.callStk_base] at hp
  exact inRange_sub hp (Nat.le_refl _) (Nat.add_le_add_left (by rw [segRunFrame_eq]; omega) _)

/-- **The frame is on the stack**: `R - 8`'s `2456` bytes (the frame and the return address)
are among the entry's scratch stack and return address. -/
theorem Sofar.frame_stack (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : InRange (c.R - 8#64) 2456 p) :
    scratchRet c.m0 (c.S + segRunFrame) p := by
  obtain ⟨hsb, hR8, -, h1, -⟩ := h.toNats
  have hn := segRunFrame_eq
  refine inRange_sub (b := c.sb) hp ?_ ?_ <;> rw [hsb, hR8] <;> omega

/-- The return address's slot of a call from the body is on the call's own stack. -/
theorem Sofar.ret_callStk (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : InRange (c.R - 8#64) 8 p) :
    c.callStk p := by
  obtain ⟨hsb, hR8, -, h1, -⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold Ctx.callStk
  rw [c.callStk_base]
  refine inRange_sub hp ?_ ?_ <;> rw [hsb, hR8] <;> omega

/-- The exits' callee stack (`Ends.CS`, a frame at `R`) is the call's own stack. -/
theorem Ctx.callStk_of_CS (c : Ctx) {p : BitVec 64} (hp : Ends.CS c.R (c.S + WalkMem.walkFrame) p) :
    c.callStk p := by
  have e : c.R - BitVec.ofNat 64 (c.S + WalkMem.walkFrame + 8) =
      c.R - 8#64 - BitVec.ofNat 64 (c.S + WalkMem.walkFrame) := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8]
  unfold Ends.CS at hp
  rw [e] at hp
  exact hp

/-- A callee's stack, RSP `R - 8` at its entry, is on the call's own stack. -/
theorem Ctx.callStk_of_scratch (c : Ctx) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    {p : BitVec 64} (hp : scratch m (c.S + WalkMem.walkFrame) p) : c.callStk p := by
  unfold scratch at hp
  rw [hrsp] at hp
  exact inRange_sub hp (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_add_right _ _) _)

/-- A callee's stack with its return address, at a call from the body, is the call's own stack. -/
theorem Ctx.callStk_of_scratchRet (c : Ctx) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    {p : BitVec 64} (hp : scratchRet m (c.S + WalkMem.walkFrame) p) : c.callStk p := by
  unfold scratchRet at hp
  rw [hrsp] at hp
  exact hp

omit [Host] in
/-- The call's stack, as numbers: from `r - (S + F)` (`F = 2448 + W`), `S + W + 8` bytes, below
`2 ^ 64` (`M`) and ending at `r - 2440`, below any `q` at or above `r - 2440`. -/
private theorem callStk_nat {r S W F M q : Nat} (hF : F = 2448 + W) (h1 : S + F ≤ r)
    (h2 : r + 8 ≤ M) :
    r - (S + F) + (S + W + 8) ≤ M ∧ r - 2440 + 2448 ≤ M ∧
      (r - 2440 ≤ q → ¬ (r - (S + F) ≤ q ∧ q < r - (S + F) + (S + W + 8))) := by
  subst hF
  omega

/-- A byte of the frame at or above `R` is off a call's own stack. -/
theorem Sofar.not_callStk (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : InRange c.R 2448 p) :
    ¬ c.callStk p := by
  obtain ⟨hsb, -, hR, h1, h2⟩ := h.toNats
  obtain ⟨n1, n2, n3⟩ := callStk_nat (q := p.toNat) segRunFrame_eq h1 h2
  have e1 : NoWrap c.sb (c.S + WalkMem.walkFrame + 8) := by
    unfold NoWrap
    rw [hsb]
    exact n1
  have e2 : NoWrap c.R 2448 := by
    unfold NoWrap
    rw [hR]
    exact n2
  unfold Ctx.callStk
  rw [c.callStk_base, ProverX64V3Clmul.Runtime.inRange_iff e1, hsb]
  rw [ProverX64V3Clmul.Runtime.inRange_iff e2, hR] at hp
  exact n3 hp.1

/-- A byte of the frame at or above `R` is on the entry's scratch stack. -/
theorem Sofar.frame_hi (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : InRange c.R 2448 p) :
    InRange (c.R - 8#64) 2456 p := by
  obtain ⟨-, hR8, hR, h1, h2⟩ := h.toNats
  have hn := segRunFrame_eq
  refine inRange_sub hp ?_ ?_ <;> rw [hR8, hR] <;> omega

/-- The stack below the entry's RSP is data memory. -/
theorem Sofar.stack_mapped (h : Sofar c σ lv tb d) {p : BitVec 64}
    (hp : scratchRet c.m0 (c.S + segRunFrame) p) : (d.get? p).isSome := by
  obtain ⟨⟨-, -, hm⟩, -⟩ := h.rtPre
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  exact hm i hi

/-- `TABLE`'s memory is off the call's scratch stack (`RunEnv.table`). -/
theorem RunEnv.table_off (henv : RunEnv c σ tb d) (h : Sofar c σ lv tb d) {p : BitVec 64}
    (hp : TableMem tb p) : ¬ scratchRet c.m0 (c.S + segRunFrame) p := by
  obtain ⟨ht, hoff, hboff⟩ := henv.table
  have hnws := h.stack_noWrap
  rcases hp with hp | ⟨hb, hbe, x, hx, hpx⟩
  · exact not_inRange_of_apart' hoff ht.2.1 hnws hp
  · subst hbe
    exact not_inRange_of_apart' (hboff hb rfl x hx) (tableBlocks_live ht x hx).2.2 hnws hpx

/-- **`Sofar` after freeing `b`**, a block of the function's own: from memory `d` to `d'` the
runtime went from `σ` to `σ'` (`Frame`) writing only the call's scratch stack and taking `b` back
(`σ'.live = σ.live.erase b`), the hole left alone; `lv'` is `lv` without `b`. -/
theorem Sofar.free (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (hb : b ∈ lv)
    (hlv : ∀ x, x ∈ lv' ↔ x ∈ lv ∧ x ≠ b)
    (hf : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRange b.1 b.2) (c.virt d)
      (c.virt d'))
    (hlive : σ'.live = σ.live.erase b) (hhole : HoleKept (c.virt d) (c.virt d'))
    (hL : Layout c) :
    Sofar c σ' lv' tb d' := by
  have hla := h.apart
  have hlv0 : ∀ x ∈ lv, x ∈ σ.live := fun x hx ↦ h.live_of_lv hx
  have hbσ : b ∈ σ.live := hlv0 b hb
  have hbm := hla.2.2 b hbσ
  have hfresh := h.fresh b hb
  have hmem' : ∀ x, x ∈ σ'.live ↔ x ∈ σ.live ∧ x ≠ b := fun x ↦ by
    rw [hlive, (nodup_live hla).mem_erase_iff, and_comm]
  have hsr : ∀ p, scratch c.m0 (c.S + segRunFrame) p → scratchRet c.m0 (c.S + segRunFrame) p :=
    fun p hp ↦ Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)
  -- A byte the runtime did not own, mapped and off `b`, it does not own now.
  have hnew : ∀ p, ¬ σ.own p → (d.get? p).isSome → ¬ InRange b.1 b.2 p → ¬ σ'.own p :=
    fun p h1 h2 h3 ho ↦ by
      rcases hf.2.2.2.2.1 p ho with h' | h' | h'
      · exact h1 h'
      · exact not_isNone_of_isSome h2 h'
      · exact h3 h'
  -- `b`'s bytes: the runtime's, unmapped at the entry, or the caller's blocks.
  have hbB : ∀ p, InRange b.1 b.2 p →
      c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p := fun p hp ↦ by
    rcases h.handed b hb with h' | ⟨-, -, h'⟩
    · exact .inr (.inr ⟨b, h', hp⟩)
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      exact (h' i hi).1
  -- The pool's reads keep their bytes.
  have hR : ∀ q, c.E.reads (c.virt d) q → d'.get? q = d.get? q := fun q hq ↦ by
    obtain ⟨h1, h2, h3⟩ := h.reads q hq
    exact hf.get_eq h1 (fun hs ↦ h2 (hsr q hs)) (hfresh.2.2.2 q hq) h3
  have hW : ∀ p, InRegions c.bl0 p → c.W p := fun p ⟨r, hr, hp⟩ ↦
    .inl ⟨r, List.mem_append_right _ hr, hp⟩
  have hroot : ∀ p, σ.own p ∨ (d.get? p).isNone ∨ InRange b.1 b.2 p →
      c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact h.own p hp
    · exact .inr (.inl (isNone_of_kept h.kept hp))
    · exact hbB p hp
  -- `TABLE`'s memory keeps its bytes and is not the runtime's.
  obtain ⟨ht, -, -⟩ := henv.table
  have hbT : ∀ p, TableMem tb p → ¬ σ.own p ∧ (d.get? p).isSome ∧ ¬ InRange b.1 b.2 p := by
    rintro p (hp | ⟨hg, hge, x, hx, hpx⟩)
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      exact ⟨ht.2.2.1 _ ⟨_, List.mem_singleton_self _, hp⟩, ht.1 i hi,
        not_inRange_of_apart' (Apart.symm ((hfresh.2.2.1 b (List.mem_singleton_self _)).1))
          ht.2.1 hbm.2.1 hp⟩
    · subst hge
      have hxl := tableBlocks_live ht x hx
      obtain ⟨i, hi, rfl⟩ := InRange.exists hpx
      exact ⟨hla.1 x hxl.1 i hi, hxl.2.1 i hi,
        not_inRange_of_apart' (Apart.symm ((hfresh.2.2.1 b (List.mem_singleton_self _)).2 hg rfl x hx))
          hxl.2.2 hbm.2.1 hpx⟩
  have hag : ∀ p, TableMem tb p → d'.get? p = d.get? p := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := hbT p hp
    exact hf.get_eq h1 (fun hs ↦ henv.table_off h hp (hsr p hs)) h3 h2
  refine
    { inv := hf.2.1
      apart := hf.2.2.1
      same := fun p hp ↦ ?_
      kept := fun p hp ↦ hf.1 p (h.kept p hp)
      own := fun p hp ↦ hroot p (hf.2.2.2.2.1 p hp)
      got := hf.2.2.2.2.2.1
      stackLive := fun x hx ↦ h.stackLive x ((hmem' x).mp hx).1
      swap := fun x ↦ ?_
      handed := fun x hx ↦ ?_
      table := fun t htt ↦ ?_
      hole := h.hole.trans hhole
      objsOff := h.objsOff
      objsLive := fun r hr x hx ↦ h.objsLive r hr x ((hmem' x).mp hx).1
      wOk := fun p hp ↦ ?_
      pool := ?_
      rtPre := ?_
      fresh := fun x hx ↦ ?_
      reads := fun q hq ↦ ?_
      tabReads := fun q hq ↦ h.tabReads q ((c.E.reads_frame _ _ hR q).mp hq)
      tabSrc := h.tabSrc
      image := h.image_agree fun q hq ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := h.ro_quiet hq
        exact hf.get_eq h1 (fun hs ↦ h3 (hsr q hs))
          (fun hin ↦ h4 (.inr ⟨b, List.mem_append_right _ hb, hin⟩)) h2
      dispOff := h.dispOff.agree hR }
  · -- memory outside the allowed bytes is the entry's
    refine (show d'.get? p = d.get? p from hf.2.2.2.1 p fun h' ↦ hp ?_).trans (h.same p hp)
    rcases h' with h' | h' | h' | h'
    · rcases hroot p (.inl h') with h'' | h'' | h''
      · exact .inl h''
      · exact .inr (.inr (.inr (.inr h'')))
      · exact .inr (.inr (.inl (hW p h'')))
    · exact .inr (.inl h')
    · rcases hroot p (.inr (.inr h')) with h'' | h'' | h''
      · exact .inl h''
      · exact .inr (.inr (.inr (.inr h'')))
      · exact .inr (.inr (.inl (hW p h'')))
    · exact .inr (.inr (.inr (.inr (isNone_of_kept h.kept h'))))
  · rw [hmem' x, h.swap x, List.mem_append, List.mem_append, hlv x]
    have hbT : b ∉ tableNew c.tb0 tb := h.not_tableNew hb hbm.2.2.2.2.1
    constructor
    · rintro ⟨h1 | h1 | h1, hne⟩
      · exact .inl h1
      · exact .inr (.inl ⟨h1, hne⟩)
      · exact .inr (.inr h1)
    · rintro (h1 | ⟨h1, hne⟩ | h1)
      · exact ⟨.inl h1, fun e ↦ hfresh.1 (e ▸ h1.2) (e ▸ h1.1)⟩
      · exact ⟨.inr (.inl h1), hne⟩
      · exact ⟨.inr (.inr h1), fun e ↦ hbT (e ▸ h1)⟩
  · obtain ⟨hxl, hne⟩ := (hlv x).mp hx
    rcases h.handed x hxl with h1 | ⟨hm, hnw, hi⟩
    · exact .inl h1
    · have hap := apart_of_pairwise hla.2.1 (hlv0 x hxl) hbσ hne
      exact .inr ⟨fun i hi' ↦ hf.1 _ (hm i hi'), hnw, fun i hi' ↦ ⟨(hi i hi').1,
        hnew _ (hi i hi').2.1 (hm i hi') (Apart.not_inRange hap hnw hbm.2.1 hi'), (hi i hi').2.2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h.table t htt
    refine ⟨DlogTableAt.swap (DlogTableAt.of_agree h1 hf.1 hag) (fun p hp ↦ ?_) ?_, h2, h3⟩
    · have := hbT p (.inl (by obtain ⟨r, hr, hpr⟩ := hp; rw [List.mem_singleton] at hr; subst hr; exact hpr))
      exact hnew p this.1 this.2.1 this.2.2
    · intro g hg x hx
      refine (hmem' x).mpr ⟨(tableBlocks_live (hg ▸ ht) x hx).1, fun e ↦ ?_⟩
      subst e
      exact not_apart_self hbm.2.2.2.2.1 ((hfresh.2.2.1 x (List.mem_singleton_self _)).2 g hg x hx)
  · refine c.E.keep σ σ' (c.virt d) (c.virt d') c.threads h.pool hf.1 hR
      (fun x hx hn ↦ (hmem' x).mpr ⟨hx, fun e ↦ hfresh.2.1 (e ▸ hn)⟩)
      (fun x hx hxn ↦ absurd ((hmem' x).mp hx).1 hxn) (fun q hq ho ↦ ?_) hhole
    rcases hf.2.2.2.2.1 q ho with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact absurd h' (hfresh.2.2.2 q hq)
  · obtain ⟨⟨hs1, hs2, hs3⟩, -, -, hsc, -, hgo⟩ := h.rtPre
    refine ⟨⟨hs1, hs2, fun i hi ↦ hf.1 _ (hs3 i hi)⟩, hf.2.1, hf.2.2.1, fun p hp ↦ ?_, hf.2.2.2.2.2.1,
      hgo⟩
    exact hnew p (hsc p hp) (h.stack_mapped hp) fun hb' ↦
      not_inRange_of_apart' (h.stackLive b hbσ) hbm.2.1 h.stack_noWrap hb' hp
  · obtain ⟨hxl, -⟩ := (hlv x).mp hx
    obtain ⟨f1, f2, f3, f4⟩ := h.fresh x hxl
    exact ⟨f1, fun hn ↦ f2 (c.E.needs_frame _ _ x hR hn), f3,
      fun q hq ↦ f4 q ((c.E.reads_frame _ _ hR q).mp hq)⟩
  · have hq' := (c.E.reads_frame _ _ hR q).mp hq
    obtain ⟨h1, h2, h3⟩ := h.reads q hq'
    exact ⟨hnew q h1 h3 (hfresh.2.2.2 q hq'), h2, by rw [hR q hq']; exact h3⟩
  · -- what the call writes itself: fewer blocks, and `b` apart from all of it
    have hwl : Wable c lv p := by
      rcases hp with hp | ⟨r, hr, hpr⟩
      · exact .inl hp
      · rcases List.mem_append.mp hr with hr | hr
        · exact .inr ⟨r, List.mem_append_left _ hr, hpr⟩
        · exact .inr ⟨r, List.mem_append_right _ ((hlv r).mp hr).1, hpr⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.wOk p hwl
    have hnb : ¬ InRange b.1 b.2 p := fun hb' ↦ by
      rcases hp with hp | ⟨r, hr, hpr⟩
      · exact not_inRange_of_apart' (h.stackLive b hbσ) hbm.2.1 h.stack_noWrap hb'
          (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _))
      · rcases List.mem_append.mp hr with hr | hr
        · exact not_inRange_of_apart' (h.objsLive r hr b hbσ) (hL.objs_noWrap r hr) hbm.2.1 hpr hb'
        · obtain ⟨hrl, hne⟩ := (hlv r).mp hr
          have hrσ := hlv0 r hrl
          exact not_inRange_of_apart' (apart_of_pairwise hla.2.1 hrσ hbσ hne)
            (hla.2.2 r hrσ).2.1 hbm.2.1 hpr hb'
    exact ⟨hnew p h1 h5 hnb, h2, fun hq ↦ h3 ((c.E.reads_frame _ _ hR p).mp hq), h4, hf.1 _ h5⟩

/-- **A leaf that calls `free` on `b`**, a block of the function's own, from RSP `R - 8` (its
only write the return address there): `free` returns to `R`, the callee-saved registers and the
direction flag kept, with `Sofar` for the runtime's new state and the blocks `lv'`, `lv` without
`b`, memory changed only on the call's own stack, where the runtime owned it and in `b`
(`Frame`). -/
theorem Sofar.free_call (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (h : Sofar c σ lv tb d)
    (henv : RunEnv c σ tb d) (hL : Layout c) (hb : b ∈ lv)
    (hlv : ∀ x, x ∈ lv' ↔ x ∈ lv ∧ x ≠ b) {st : MachineState}
    (hpc : st.pc = Kraken.label! "free") (hrsp : rspOf st.data = c.R - 8#64)
    (hdf : st.data.df = false) (hrdi : reg st.data .rdi = b.1) (hk : Kept d st.data.dmem)
    (hsame : SameOutside d st.data.dmem (InRange (c.R - 8#64) 8)) {Q : MachineState → Prop}
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = c.R →
      NativeRustcX64.Saved st.data st'.data → st'.data.df = false → Sofar c σ' lv' tb st'.data.dmem →
      Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d) (c.virt st'.data.dmem) →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hsr : ∀ p, scratch c.m0 (c.S + segRunFrame) p → scratchRet c.m0 (c.S + segRunFrame) p :=
    fun p hp ↦ Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)
  have hsc : ∀ p, InRange (c.R - 8#64) 8 p → scratch c.m0 (c.S + segRunFrame) p := fun p hp ↦
    c.call_scratch (h.ret_callStk hp)
  -- The call's precondition: the entry's, `2448` bytes pushed.
  have hpre0 : RtPre c.rt (c.S + WalkMem.walkFrame + 2448) σ (c.virt d) := by
    rw [show c.S + WalkMem.walkFrame + 2448 = c.S + segRunFrame by rw [segRunFrame_eq]; omega]
    exact h.rtPre
  have hpre : RtPre c.rt (c.S + WalkMem.walkFrame) σ st.data :=
    RtPre.of_push hpre0 (by rw [hrsp, c.R_sub8]; rfl) hk fun p hp ↦ hsame p fun h' ↦ hp
      (show InRange (rspOf c.m0 - BitVec.ofNat 64 2448) 2448 p from
        inRange_sub (c.R_sub8 ▸ h') (Nat.le_refl _) (Nat.add_le_add_left (by decide) _))
  have hbσ : b ∈ σ.live := h.live_of_lv hb
  have hbm := h.apart.2.2 b hbσ
  have hl : (reg st.data .rdi, b.2) ∈ σ.live := by rw [hrdi]; exact hbσ
  have hmp : Mapped st.data.dmem (reg st.data .rdi) b.2 := by
    rw [hrdi]; exact fun i hi ↦ hk _ (hbm.1 i hi)
  have hnw : NoWrap (reg st.data .rdi) b.2 := by rw [hrdi]; exact hbm.2.1
  refine Eventually.bind (Spec.apply (hfree σ b.2) hpc ⟨⟨hpre, .inr ⟨hl, hmp, hnw⟩⟩, hdf⟩)
    fun st' ⟨h1, h2, ⟨σ', hp, hhole⟩, h4⟩ ↦ ?_
  rcases hp with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · rw [hrdi] at h0
    exact absurd h0 hbm.2.2.1
  rw [hrdi] at hpost hlive
  have F1 : Frame c.rt σ σ (InRange (c.R - 8#64) 8) (fun _ ↦ False) (c.virt d) st.data :=
    Frame.of_writes h.rtPre hk hsame fun p hp ↦ hsr p (hsc p hp)
  have hS : ∀ p, scratch st.data (c.S + WalkMem.walkFrame) p → c.callStk p :=
    fun _ hp ↦ c.callStk_of_scratch hrsp hp
  have F : Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d) (c.virt st'.data.dmem) :=
    ((F1.trans (Frame.of_post hpost)).mono (fun p hp ↦ hp.elim (h.ret_callStk ·) (hS p))
      fun p hp ↦ hp.resolve_left id).congr rfl
  have hhole' : HoleKept (c.virt d) (c.virt st'.data.dmem) :=
    (HoleKept.of_sameOutside (m := c.virt d) (m' := st.data) hsame
      fun p hp ↦ h.stack_mapped (hsr p (hsc p hp))).trans hhole
  exact cont st' σ' h1 (by rw [h2, hrsp]; exact BitVec.sub_add_cancel _ _) hpost.1 h4
    (h.free henv hb hlv (F.mono (fun p hp ↦ c.call_scratch hp) fun _ hp ↦ hp) hlive hhole' hL) F


/-! ## A cut's frees, as an exit's (`Ends.Drop`) -/

/-- **A frame word above `R` survives a call** from `R - 8` that freed `b`, a block of `lv`:
the frame is on the stack (not the runtime's, off `b`), above the call's own stack. -/
theorem Sofar.frame_word (h : Sofar c σ lv tb d) {σ' : RtState} {d' : DataMem}
    (F : Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d) (c.virt d')) (hb : b ∈ lv)
    {o n v : Nat} (hon : o + n ≤ 2448) (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) :
    WordAt d' (c.R + BitVec.ofNat 64 o) n v := by
  obtain ⟨-, -, hla, hsc, -⟩ := h.rtPre
  obtain ⟨-, -, hR, h1, h2⟩ := h.toNats
  have hbσ : b ∈ σ.live := h.live_of_lv hb
  refine ProverAsm.Runtime.WordAt.of_agree hw fun i hi ↦ ?_
  have hin : InRange c.R 2448 (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    ProverAsm.Commit.X64.inRange_off _ (by omega)
  have hst := h.frame_stack (h.frame_hi hin)
  exact F.get_eq (hsc _ hst) (h.not_callStk hin)
    (fun hb' ↦ not_inRange_of_apart' (h.stackLive b hbσ) (hla.2.2 b hbσ).2.1 h.stack_noWrap hb' hst)
    (h.stack_mapped hst)


/-- The stack below the entry's RSP, with the return address. -/
abbrev Ctx.stk (c : Ctx) : Region :=
  (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8)

/-- **What a free of `b` leaves alone**: a byte not the runtime's, mapped, off the call's own
stack and off `b`. -/
theorem free_get_eq {σ' : RtState} {d d' : DataMem}
    (F : Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d) (c.virt d')) {p : BitVec 64}
    (ho : ¬ σ.own p) (hs : ¬ scratchRet c.m0 (c.S + segRunFrame) p) (hb : ¬ InRange b.1 b.2 p)
    (hm : (d.get? p).isSome) : d'.get? p = d.get? p :=
  F.get_eq ho (fun hc ↦ hs (Nat.lt_of_lt_of_le (c.call_scratch hc) (Nat.le_add_right _ _))) hb hm

/-- **A free of `b` gives the runtime only `b`**: a byte it did not own, mapped and off `b`, it
does not own after. -/
theorem free_not_own {σ' : RtState} {d d' : DataMem}
    (F : Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d) (c.virt d')) {p : BitVec 64}
    (ho : ¬ σ.own p) (hm : (d.get? p).isSome) (hb : ¬ InRange b.1 b.2 p) : ¬ σ'.own p := fun h' ↦ by
  rcases F.2.2.2.2.1 p h' with h'' | h'' | h''
  · exact ho h''
  · exact not_isNone_of_isSome hm h''
  · exact hb h''

/-- **The `Mem` held after a free of `b`**, a block of `lv` none of the `Mem`'s, its links' empty
group (if any) apart from the stack and the live blocks. -/
theorem MemHeld.free_keep (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) {σ' : RtState}
    {d' : DataMem} (F : Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d) (c.virt d'))
    (hlive : σ'.live = σ.live.erase b) (hb : b ∈ lv) {hm : WalkMem.MemHdrs}
    {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow}
    (H : WalkMem.MemHeld σ d c.ma hm x tb) (hbl : ∀ y ∈ hm.blocks x, y ≠ b)
    (hes : WalkMem.EmptyGroupOk σ d c.ma (c.stk :: σ.live)) :
    WalkMem.MemHeld σ' d' c.ma hm x tb := by
  have hla := h.apart
  have hbσ : b ∈ σ.live := h.live_of_lv hb
  have hbm := hla.2.2 b hbσ
  have hmem' : ∀ y, y ∈ σ'.live ↔ y ∈ σ.live ∧ y ≠ b := fun y ↦ by
    rw [hlive, (nodup_live hla).mem_erase_iff, and_comm]
  have hnwS := h.stack_noWrap
  have hfresh := h.fresh b hb
  obtain ⟨ht, hoff, hboff⟩ := henv.table
  have hdisj := H.disj
  -- The `Mem`'s bytes: the runtime's not, mapped, off the stack and `b`.
  have hFoot : ∀ p, WalkMem.memFoot c.ma hm x p → ¬ σ.own p ∧ (d.get? p).isSome ∧
      ¬ scratchRet c.m0 (c.S + segRunFrame) p ∧ ¬ InRange b.1 b.2 p := by
    rintro p (⟨r, hr, hp⟩ | ⟨h0, hp⟩)
    · have hnwr : NoWrap r.1 r.2 := hdisj.1 r hr
      refine ⟨H.notOwned p ⟨r, hr, hp⟩, ?_, ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact H.mapped i hi
        · exact (H.live r hr').2.1 i hi
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact not_inRange_of_apart' (h.objsOff _ (by simp [objRegions])) hnwr hnwS hp
        · exact not_inRange_of_apart' (h.stackLive r (H.live r hr').1) hnwr hnwS hp
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact not_inRange_of_apart' (h.objsLive _ (by simp [objRegions]) b hbσ) hnwr hbm.2.1 hp
        · exact not_inRange_of_apart'
            (apart_of_pairwise hla.2.1 (H.live r hr').1 hbσ (hbl r hr')) hnwr hbm.2.1 hp
    · obtain ⟨hw1, hw2⟩ := WalkMem.links_words H.full
      obtain ⟨hnw, hby, hno, -, hap⟩ := hes hm.ctrl hw1 (by rw [← h0]; exact hw2)
      obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      refine ⟨hno _ ⟨_, List.mem_singleton_self _, hp⟩, ?_,
        not_inRange_of_apart' (hap _ List.mem_cons_self) hnw hnwS hp,
        not_inRange_of_apart' (hap _ (List.mem_cons_of_mem _ hbσ)) hnw hbm.2.1 hp⟩
      have := hby i (by simp; omega)
      rw [this]; rfl
  -- `TABLE`'s bytes likewise.
  have hTab : ∀ p, TableMem tb p → ¬ σ.own p ∧ (d.get? p).isSome ∧
      ¬ scratchRet c.m0 (c.S + segRunFrame) p ∧ ¬ InRange b.1 b.2 p := by
    rintro p (hp | ⟨g, hge, y, hy, hpy⟩)
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      exact ⟨ht.2.2.1 _ ⟨_, List.mem_singleton_self _, hp⟩, ht.1 i hi,
        not_inRange_of_apart' hoff ht.2.1 hnwS hp,
        not_inRange_of_apart' (Apart.symm ((hfresh.2.2.1 b (List.mem_singleton_self _)).1))
          ht.2.1 hbm.2.1 hp⟩
    · subst hge
      have hyl := tableBlocks_live ht y hy
      obtain ⟨i, hi, rfl⟩ := InRange.exists hpy
      exact ⟨hla.1 y hyl.1 i hi, hyl.2.1 i hi,
        not_inRange_of_apart' (hboff g rfl y hy) hyl.2.2 hnwS hpy,
        not_inRange_of_apart' (Apart.symm ((hfresh.2.2.1 b (List.mem_singleton_self _)).2 g rfl y hy))
          hyl.2.2 hbm.2.1 hpy⟩
  refine WalkMem.MemHeld.frame H F.1 (fun p hp ↦ ?_) (fun y hy ↦ (hmem' y).mpr ⟨(H.live y hy).1, hbl y hy⟩)
    (fun g hg y hy ↦ (hmem' y).mpr ⟨(tableBlocks_live (hg ▸ ht) y hy).1, fun e ↦ ?_⟩)
    (fun y hy hny ↦ absurd ((hmem' y).mp hy).1 hny) F.2.2.2.2.1 fun p hp ↦
      ⟨fun hf ↦ (hFoot p hf).2.2.2 hp, fun ht' ↦ (hTab p ht').2.2.2 hp⟩
  · rcases hp with hp | hp
    · obtain ⟨h1, h2, h3, h4⟩ := hFoot p hp
      exact free_get_eq F h1 h3 h4 h2
    · obtain ⟨h1, h2, h3, h4⟩ := hTab p hp
      exact free_get_eq F h1 h3 h4 h2
  · subst e
    exact not_apart_self hbm.2.2.2.2.1 ((hfresh.2.2.1 y (List.mem_singleton_self _)).2 g hg y hy)

/-- **The links' empty group after a free of `b`**: still apart from the stack and the live
blocks, its bytes kept. -/
theorem EmptyGroupOk.free_keep (h : Sofar c σ lv tb d) {σ' : RtState} {d' : DataMem}
    (F : Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d) (c.virt d'))
    (hlive : σ'.live = σ.live.erase b) (hb : b ∈ lv)
    (hma : SegWalk.AgreeAt d' d c.ma WalkMem.memBytes)
    (hes : WalkMem.EmptyGroupOk σ d c.ma (c.stk :: σ.live)) :
    WalkMem.EmptyGroupOk σ' d' c.ma (c.stk :: σ'.live) := by
  have hla := h.apart
  have hbσ : b ∈ σ.live := h.live_of_lv hb
  have hbm := hla.2.2 b hbσ
  have hnwS := h.stack_noWrap
  intro ctrl hc h0
  have hc' : WordAt d (c.ma + 696#64) 8 ctrl.toNat := SegWalk.wAgreeLit 696 hc hma (by decide)
  have h0' : WordAt d (c.ma + 704#64) 8 0 := SegWalk.wAgreeLit 704 h0 hma (by decide)
  obtain ⟨hnw, hby, hno, hgot, hap⟩ := hes ctrl hc' h0'
  have hoff : ∀ i < 16, ¬ σ.own (ctrl + BitVec.ofNat 64 i) ∧
      (d.get? (ctrl + BitVec.ofNat 64 i)).isSome ∧
      ¬ scratchRet c.m0 (c.S + segRunFrame) (ctrl + BitVec.ofNat 64 i) ∧
      ¬ InRange b.1 b.2 (ctrl + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨hno _ ⟨_, List.mem_singleton_self _, ProverAsm.Commit.X64.inRange_add _ hi⟩,
      by rw [hby i (by simp; omega)]; rfl,
      Apart.not_inRange (hap _ List.mem_cons_self) hnw hnwS hi,
      Apart.not_inRange (hap _ (List.mem_cons_of_mem _ hbσ)) hnw hbm.2.1 hi⟩
  refine ⟨hnw, fun i hi ↦ ?_, fun p ⟨r, hr, hp⟩ ↦ ?_, hgot, fun r hr ↦ ?_⟩
  · have hi' : i < 16 := by simpa using hi
    obtain ⟨h1, h2, h3, h4⟩ := hoff i hi'
    rw [free_get_eq F h1 h3 h4 h2]; exact hby i hi
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    obtain ⟨h1, h2, -, h4⟩ := hoff i hi
    exact free_not_own F h1 h2 h4
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hap _ List.mem_cons_self
    · refine hap _ (List.mem_cons_of_mem _ ?_)
      rw [hlive] at hr
      exact List.erase_subset hr

/-- **The cut as an exit's base** (`Ends.Base`): RSP `R`, calls with `S + walkFrame` bytes of
stack from `R - 8`, the frame `2456` bytes from `R - 8`, the blocks `bl` (some of `lv`, without
repeats) to free. -/
theorem Sofar.toBase (h : Sofar c σ lv tb d) {m : MachineData} (hd : m.dmem = d)
    (hrsp : rspOf m = c.R) (hdf : m.df = false) {bl : List Region} (hbl : ∀ x ∈ bl, x ∈ lv)
    (hnd : bl.Nodup) : Ends.Base c.rt (c.S + WalkMem.walkFrame) 2456 c.R σ bl m := by
  subst hd
  obtain ⟨-, -, hla, hsc, -, hgo⟩ := h.rtPre
  obtain ⟨hsb, hR8, hR, h1, h2⟩ := h.toNats
  have hn := segRunFrame_eq
  have hCS : c.R - BitVec.ofNat 64 (c.S + WalkMem.walkFrame + 8) = c.sb := by
    rw [← c.callStk_base, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8]
  have hlive : ∀ x ∈ bl, x ∈ σ.live := fun x hx ↦ h.live_of_lv (hbl x hx)
  have hstk := h.stackLive
  have hpre' : RtPre c.rt (c.S + WalkMem.walkFrame + 8 + 2440) σ (c.virt m.dmem) := by
    rw [show c.S + WalkMem.walkFrame + 8 + 2440 = c.S + segRunFrame by rw [hn]; omega]
    exact h.rtPre
  refine
    { rsp := hrsp
      df := hdf
      rt := RtPre.of_push hpre' (by rw [hrsp]; rfl) (fun _ h ↦ h) fun _ _ ↦ rfl
      frameLe := by decide
      frameNoWrap := by unfold NoWrap at h2 ⊢; rw [hR8]; omega
      frameMapped := fun i hi ↦ h.stack_mapped (h.frame_stack (ProverAsm.Commit.X64.inRange_add _ hi))
      frameOwn := fun p hp ↦ hsc p (h.frame_stack hp)
      frameGot := fun l hl i hi hin ↦ hgo l hl i hi (h.frame_stack hin)
      live := fun x hx ↦ ⟨hlive x hx, (hla.2.2 x (hlive x hx)).1, (hla.2.2 x (hlive x hx)).2.1⟩
      disj := hnd.pairwise_of_forall_ne fun a ha b hb hne ↦
        apart_of_pairwise hla.2.1 (hlive a ha) (hlive b hb) hne
      pos := fun x hx ↦ (hla.2.2 x (hlive x hx)).2.2.2.2.1
      own := fun x hx p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := InRange.exists hp
        exact hla.1 x (hlive x hx) i hi
      frame := fun x hx ↦ Apart.symm (ProverAsm.Commit.X64.Apart.sub
        (Apart.symm (hstk x (hlive x hx))) (by rw [hR8]; rw [hsb] ; omega)
        (by rw [hR8]; rw [hsb]; omega))
      stack := fun x hx ↦ by
        rw [hCS]
        exact Apart.symm (ProverAsm.Commit.X64.Apart.sub (Apart.symm (hstk x (hlive x hx)))
          (Nat.le_refl _) (Nat.add_le_add_left (by rw [hn]; omega) _)) }

/-- **A cut's leaf that calls `free` on `b`**, a block of `lv`, in the exit's environment
(`Ends.denv`, the frame `2456` bytes from `R - 8`) from the machine `m` at RSP `R`: `free`
returns past the call at RSP `R`, the callee-saved registers as at the leaf, with `Sofar` for
`lv'` (`lv` without `b`) and the call's `Frame`. -/
theorem Sofar.free_leaf (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) {m : MachineData}
    (h : Sofar c σ lv tb m.dmem) (henv : RunEnv c σ tb m.dmem)
    (hL : Layout c)
    (hdf : m.df = false) (hb : b ∈ lv) (hlv : ∀ x, x ∈ lv' ↔ x ∈ lv ∧ x ≠ b)
    {ex : List Region} {ret : BitVec 64} (hwf : (Ends.denv 2456 c.R m ex ret).WFRo) {lf : NativeRustcX64.Sym.Leaf}
    {k i : Nat} {st : MachineState} (hl : lf.Holds (Ends.denv 2456 c.R m ex ret) k st)
    {t : NativeRustcX64.Sym} (hstop : lf.stop = NativeRustcX64.Sym.Stop.callAt t i)
    (ht : t.eval (Ends.denv 2456 c.R m ex ret) = (Kraken.label! "free").toBitVec)
    (hmem : lf.S.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp' : lf.S.reg .rsp = some (.ptr 0 0))
    {x : NativeRustcX64.Sym} (hrdi : lf.S.reg .rdi = some x) (hx : x.eval (Ends.denv 2456 c.R m ex ret) = b.1)
    {Q : MachineState → Prop}
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + i) → rspOf st'.data = c.R →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      st'.data.df = false → Sofar c σ' lv' tb st'.data.dmem →
      Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt m.dmem) (c.virt st'.data.dmem) →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  obtain ⟨-, hR8, -, h1', h2'⟩ := h.toNats
  have hR8w : NoWrap (c.R - 8#64) 8 := by unfold NoWrap at h2' ⊢; rw [hR8]; omega
  have hb0 : (Ends.denv 2456 c.R m ex ret).base 0 = c.R - 8#64 := NativeRustcX64.Sym.Env.base_eq rfl
  have hrsp1 : rspOf st.data = c.R - 8#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp']
    show (Ends.denv 2456 c.R m ex ret).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hso : SameOutside m.dmem st.data.dmem (InRange (c.R - 8#64) 8) := fun q hq ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ ↦ hq (by
      rw [hmem, List.mem_singleton] at hw
      subst hw
      change ((c.R - 8#64, 2456) :: (gotAddr "free", 8) :: ex)[0]? = some (b', sz) at hb'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'
      have hb1 : b' = c.R - 8#64 := (congrArg Prod.fst hb').symm
      subst hb1
      rw [ProverX64V3Clmul.Runtime.inRange_iff hR8w, hR8]
      change (c.R - 8#64).toNat + 0 ≤ q.toNat at h1
      change q.toNat < (c.R - 8#64).toNat + 0 + 8 at h2
      omega)
  have hpcf : st.pc = Kraken.label! "free" := by rw [hpc.1, ht]; simp
  exact h.free_call hfree henv hL hb hlv hpcf hrsp1 (hm.df.trans hdf) ((hm.regs .rdi _ hrdi).trans hx)
    (hm.kept_ro hwf) hso fun st' σ' hpc' hrsp'' hsv hdf' hS hF ↦
      cont st' σ' (hpc'.trans hpc.2) hrsp'' hsv.1 hdf' hS hF

end

end ProverX64V3Clmul.Execute.SegRun.Top
