module

public import ProverAsm.Commit.X64.Mem
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# `segments::run` by its cuts (x86-64): `Sofar` across a `free`

A cut of `segments::run` frees a block of its own (`b ∈ lv`, not one of the caller's `bl0`): the
call is made from RSP `R - 8` (the return address at `R - 8`), with `S + walkFrame` bytes of stack
below it, all of them inside the call's scratch (`S + segRunFrame` below the entry's RSP).

- `free_get_eq`, `free_not_own`: what the run of a `free` (a `Frame`) leaves alone;
- `Sofar.toBase`: the cut as an exit's base, whose frees are `Ends.Drop`'s.

`Sofar` after such a run: `Sofar.frees` (`Top.Sofar.Frees`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.KeccakGkr (Frame Frame.get_eq not_isNone_of_isSome apart_of_pairwise)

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

/-- The exits' callee stack (`Ends.CS`, a frame at `R`) is the call's own stack. -/
theorem Ctx.callStk_of_CS (c : Ctx) {p : BitVec 64} (hp : Ends.CS c.R (c.S + WalkMem.walkFrame) p) :
    c.callStk p := by
  have e : c.R - BitVec.ofNat 64 (c.S + WalkMem.walkFrame + 8) =
      c.R - 8#64 - BitVec.ofNat 64 (c.S + WalkMem.walkFrame) := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8]
  unfold Ends.CS at hp
  rw [e] at hp
  exact hp

/-- **`TABLE`'s memory is off the call's stack**, from the three facts on `TABLE` (`RunEnv.table`, `SegRunPre.table`). -/
theorem table_off_stk (ht : DlogTableAt σ d tb ∧ TableOffStack (c.virt d) (c.S + segRunFrame) ∧
    TableBlocksOffStack tb (c.virt d) (c.S + segRunFrame)) (h : Sofar c σ lv tb d) {p : BitVec 64}
    (hp : TableMem tb p) : ¬ scratchRet c.m0 (c.S + segRunFrame) p := by
  obtain ⟨ht, hoff, hboff⟩ := ht
  have hnws := h.stack_noWrap
  rcases hp with hp | ⟨hb, hbe, x, hx, hpx⟩
  · exact not_inRange_of_apart' hoff ht.2.1 hnws hp
  · subst hbe
    exact not_inRange_of_apart' (hboff hb rfl x hx) (tableBlocks_live ht x hx).2.2 hnws hpx

/-- **`TABLE`'s memory is off the call's stack**, in the callees' environment. -/
theorem RunEnv.table_off (henv : RunEnv c σ tb d) (h : Sofar c σ lv tb d) {p : BitVec 64}
    (hp : TableMem tb p) : ¬ scratchRet c.m0 (c.S + segRunFrame) p :=
  table_off_stk henv.table h hp

/-! ## A cut's frees, as an exit's (`Ends.Drop`) -/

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

/-- **The cut as an exit's base** (`Ends.Base`): RSP `R`, calls with `S + walkFrame` bytes of
stack from `R - 8`, the frame `2456` bytes from `R - 8`, the blocks `bl` (some of `lv`, without
repeats) to free. -/
theorem Sofar.toBase (h : Sofar c σ lv tb d) (h16 : (rspOf c.m0).toNat % 16 = 8) {m : MachineData} (hd : m.dmem = d)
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
      al := by omega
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

end

end ProverX64V3Clmul.Execute.SegRun.Top
