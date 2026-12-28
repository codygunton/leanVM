module

public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Execute.Ends.Basic

/-!
# A walk's exits: freeing from its frame (x86-64)

`walk::<Mem>`'s and `walk::<Segment>`'s exits free blocks (`free`, through its GOT slot or a
register) and call drop glue from the loop's RSP `R`. Between two calls they only read their frame,
so they run in an environment (`denv F R`) whose region `0` is the frame (`F` bytes from `R - 8`, a
slot `o` at `o + 8`), region `1` `free`'s GOT slot and then the exit's own (a chunk's header), all
read-only but the frame.

`Base rt Sc F R σ bl me`: what an exit needs of the loop's state at its start `me`: RSP `R`, the
runtime's precondition for calls with `Sc` bytes of stack (and the return slot), the frame data
memory none the runtime's, the loop's blocks `bl` live, apart from each other, the frame and the
callees' stack (`CS R Sc`).

`Dropping rt Sc R σ EW X me d σ' m`: since `me`, the machine at `m` has RSP `R`, and memory changed
only in the callees' stack, in the exit's own writes `X` (within `EW`) and in the blocks `d` given
back, the runtime in `σ'` with `d` erased from its live blocks. `DroppingH` adds that the run left
the hole alone (`HoleKept me m`), as `walk::<Segment>`'s error exit needs.

- `Dropping.get_eq`, `Dropping.slot`, `Dropping.block_eq`: memory the exit has not given back keeps
  its value;
- `Dropping.rtPre`: the runtime's precondition for a call from `R`;
- `Dropping.wf`, `Dropping.dmatch`, `Dropping.cmatch`: the environment and a symbolic state at `m`;
- `Dropping.free_leaf`: a walk's leaf that calls `free` on a live block of the loop's, the next of
  `d`, returns past the call in `Dropping` with the block given back, the hole left alone since the
  leaf; `DroppingH.free_leaf`, `DroppingH.of_leaf`: the same in `DroppingH`;
- `ends_post`: the walk's `RtPost` and live blocks from its entry, given its run to the exit.
-/

namespace ProverX64V3Clmul.Execute.Ends

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.KeccakGkr (Frame eraseAll InBlocks free_call_off toNat_sub_of_le scratchRet_iff
  scratch_iff not_inRange_of_apart' eraseAll_concat not_isNone_of_isSome)

@[expose] public section

/-- The callees' stack below a frame at `R`: `Sc` bytes and the calls' return slot. -/
def CS (R : BitVec 64) (Sc : Nat) (p : BitVec 64) : Prop :=
  InRange (R - BitVec.ofNat 64 (Sc + 8)) (Sc + 8) p

/-- **The exits' environment** at `m`: the frame (`F` bytes from `R - 8`), `free`'s GOT slot, then
`ex`; all but the frame read-only; `ret` the return address of the walk's calls. -/
def denv [Kraken.Labels] (F : Nat) (R : BitVec 64) (m : MachineData) (ex : List Region)
    (ret : BitVec 64) : Env :=
  { Env.ofMachine m ((R - 8#64, F) :: (gotAddr "free", 8) :: ex) (ret := ret) with roRegions := [1, 2] }

/-- **An exit's symbolic state**: the frame and `free`'s GOT slot, RSP `R` (`.ptr 0 8`), the words
`ws` of the frame. -/
def exitS (F : Nat) (ws : List Write := []) : SState :=
  { initRo [1, 2] [F, 8] [(.rsp, .ptr 0 8)] [(gotLabel "free", 1)] with known := ws }

/-- **What an exit needs of the loop's state `me`**: RSP `R`, the direction flag clear, the
runtime's precondition for calls with `Sc` bytes of stack; the frame (`F` bytes from `R - 8`) data
memory, not wrapping, none the runtime's, apart from its GOT slots; the loop's blocks `bl` live,
pairwise apart, of positive size, none the runtime's, apart from the frame and the callees'
stack. -/
structure Base [Kraken.Labels] (rt : Runtime) (Sc F : Nat) (R : BitVec 64) (σ : RtState)
    (bl : List Region) (me : MachineData) : Prop where
  rsp : rspOf me = R
  df : me.df = false
  rt : RtPre rt (Sc + 8) σ me
  frameLe : 16 ≤ F
  frameNoWrap : NoWrap (R - 8#64) F
  frameMapped : Mapped me.dmem (R - 8#64) F
  frameOwn : ∀ p, InRange (R - 8#64) F p → ¬ σ.own p
  frameGot : GotApart (R - 8#64) F
  live : BlocksLive σ me.dmem bl
  disj : bl.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2
  pos : ∀ b ∈ bl, 0 < b.2
  own : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬ σ.own p
  frame : ∀ b ∈ bl, Apart b.1 b.2 (R - 8#64) F
  stack : ∀ b ∈ bl, Apart b.1 b.2 (R - BitVec.ofNat 64 (Sc + 8)) (Sc + 8)

/-- **The exit's run from its state `me`**, the blocks `d` given back, its own writes `X` (within
`EW`). -/
structure Dropping [Kraken.Labels] (rt : Runtime) (Sc : Nat) (R : BitVec 64) (σ : RtState)
    (EW X : BitVec 64 → Prop) (me : MachineData) (d : List Region) (σ' : RtState)
    (m : MachineData) : Prop where
  rsp : rspOf m = R
  df : m.df = false
  frame : Frame rt σ σ' (fun p ↦ CS R Sc p ∨ X p) (InBlocks d) me m
  live : σ'.live = eraseAll d σ.live
  xw : ∀ p, X p → EW p

/-- **The exit's run that also leaves the hole alone** (`HoleKept`), as `walk::<Segment>`'s error
exit needs it for `SegWalkPost`: its walks write data memory, `free`'s post states it. -/
structure DroppingH [Kraken.Labels] (rt : Runtime) (Sc : Nat) (R : BitVec 64) (σ : RtState)
    (EW X : BitVec 64 → Prop) (me : MachineData) (d : List Region) (σ' : RtState)
    (m : MachineData) : Prop extends Dropping rt Sc R σ EW X me d σ' m where
  hole : HoleKept me m

/-- The exit writes nothing but its calls' return slot. -/
abbrev NoX : BitVec 64 → Prop := fun _ ↦ False

end

/-! ## Addresses around the frame -/

public section

variable [Kraken.Labels] {rt : Runtime} {Sc F : Nat} {R : BitVec 64} {σ : RtState} {bl : List Region}
  {me : MachineData}

/-- The numbers of `R` and the stack below it. -/
theorem Base.R_bounds (B : Base rt Sc F R σ bl me) : Sc + 8 ≤ R.toNat ∧ R.toNat + 8 ≤ 2 ^ 64 := by
  have := B.rt.1
  unfold StackOk at this
  rw [B.rsp] at this
  exact ⟨this.1, this.2.1⟩

/-- `R - 8`, as a number. -/
theorem Base.R8 (B : Base rt Sc F R σ bl me) : (R - 8#64).toNat = R.toNat - 8 :=
  toNat_sub_of_le (S := 8) (by have := B.R_bounds; omega)

/-- The callees' stack does not wrap. -/
theorem Base.cs_noWrap (B : Base rt Sc F R σ bl me) :
    NoWrap (R - BitVec.ofNat 64 (Sc + 8)) (Sc + 8) := by
  have := B.R_bounds
  unfold NoWrap; rw [toNat_sub_of_le this.1]; omega

/-- The callees' stack, as numbers. -/
theorem Base.cs_iff (B : Base rt Sc F R σ bl me) {p : BitVec 64} :
    CS R Sc p ↔ R.toNat - (Sc + 8) ≤ p.toNat ∧ p.toNat < R.toNat := by
  obtain ⟨h1, h2⟩ := B.R_bounds
  unfold CS
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_sub_of_le h1]; omega), toNat_sub_of_le h1]
  omega

/-- The frame, as numbers: from `R - 8`, `F` bytes. -/
theorem Base.frame_iff (B : Base rt Sc F R σ bl me) {p : BitVec 64} :
    InRange (R - 8#64) F p ↔ R.toNat - 8 ≤ p.toNat ∧ p.toNat < R.toNat - 8 + F := by
  have hnw := B.frameNoWrap
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, B.R8]

/-- A byte of the frame at or above `R` is not the callees' stack. -/
theorem Base.frame_not_cs (B : Base rt Sc F R σ bl me) {p : BitVec 64} (hp : R.toNat ≤ p.toNat) :
    ¬ CS R Sc p :=
  fun hc ↦ by have := (B.cs_iff.mp hc).2; omega

/-- A byte of a block is not the frame's. -/
theorem Base.frame_not_block (B : Base rt Sc F R σ bl me) {p : BitVec 64}
    (hp : InRange (R - 8#64) F p) : ¬ InRegions bl p := fun ⟨b, hb, hpb⟩ ↦
  not_inRange_of_apart' (B.live b hb).2.2 B.frameNoWrap (B.frame b hb) hpb hp

/-- A byte of a block is not the callees' stack. -/
theorem Base.block_not_cs (B : Base rt Sc F R σ bl me) {b : Region} (hb : b ∈ bl) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ CS R Sc p :=
  fun hc ↦ not_inRange_of_apart' (B.live b hb).2.2 B.cs_noWrap (B.stack b hb) hp hc

/-- A byte of a block is off the stack of a call from `R`. -/
theorem Base.block_off (B : Base rt Sc F R σ bl me) {b : Region} (hb : b ∈ bl) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ scratchRet me (Sc + 8) p := by
  intro hs
  obtain ⟨h1, h2⟩ := B.R_bounds
  unfold scratchRet at hs
  rw [B.rsp] at hs
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_sub_of_le h1]; omega),
    toNat_sub_of_le h1] at hs
  by_cases hq : p.toNat < R.toNat
  · exact B.block_not_cs hb hp (B.cs_iff.mpr ⟨by omega, hq⟩)
  · exact B.frame_not_block (B.frame_iff.mpr ⟨by omega, by have := B.frameLe; omega⟩) ⟨b, hb, hp⟩

/-- **A slot's byte**, as a number, in the frame. -/
theorem Base.slot_byte (B : Base rt Sc F R σ bl me) {o i : Nat} (hoi : o + i + 8 < F) :
    (R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = R.toNat + (o + i) ∧
      InRange (R - 8#64) F (R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hnw : (R - 8#64).toNat + F ≤ 2 ^ 64 := B.frameNoWrap
  have hR8 := B.R8
  have := B.R_bounds
  have ht : (R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = R.toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
  refine ⟨ht, ?_⟩
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num hR8 (by omega), ht]
  omega

end

/-! ## The exit's run -/

public section

variable [Kraken.Labels] {rt : Runtime} {Sc F : Nat} {R : BitVec 64} {σ σ' : RtState}
  {bl d : List Region} {me m : MachineData} {EW X : BitVec 64 → Prop}

/-- **No run yet.** -/
theorem Base.dropping (B : Base rt Sc F R σ bl me) : Dropping rt Sc R σ EW NoX me [] σ me :=
  ⟨B.rsp, B.df, ProverX64V3Clmul.KeccakGkr.Frame.refl B.rt, rfl, fun _ h ↦ h.elim⟩

/-- **No run yet**, the hole as at the start. -/
theorem Base.droppingH (B : Base rt Sc F R σ bl me) : DroppingH rt Sc R σ EW NoX me [] σ me :=
  ⟨B.dropping, HoleKept.refl me⟩

/-- **Memory not given back keeps its value**: a byte the runtime did not own, off the callees'
stack, the exit's writes and the blocks given back. -/
theorem Dropping.get_eq (D : Dropping rt Sc R σ EW X me d σ' m) {p : BitVec 64} (ho : ¬ σ.own p)
    (hc : ¬ CS R Sc p) (hX : ¬ X p) (hb : ¬ InBlocks d p) (hm : (me.dmem.get? p).isSome) :
    m.dmem.get? p = me.dmem.get? p :=
  D.frame.get_eq ho (fun h ↦ h.elim hc hX) hb hm

/-- **The runtime's precondition for a call from `R`**, the blocks given back the loop's. -/
theorem Dropping.rtPre (D : Dropping rt Sc R σ EW X me d σ' m) (B : Base rt Sc F R σ bl me)
    (hd : ∀ b ∈ d, b ∈ bl) : RtPre rt (Sc + 8) σ' m :=
  ProverX64V3Clmul.KeccakGkr.RtPre.of_frame B.rt D.frame (D.rsp.trans B.rsp.symm) le_rfl
    fun _ ⟨b, hb, hp⟩ ↦ B.block_off (hd b hb) hp

/-- **The exit's run at another machine** of the same memory, RSP and direction flag. -/
theorem Dropping.congr (D : Dropping rt Sc R σ EW X me d σ' m) {m' : MachineData}
    (hd : m'.dmem = m.dmem) (hr : rspOf m' = rspOf m) (hdf : m'.df = m.df) :
    Dropping rt Sc R σ EW X me d σ' m' :=
  ⟨hr.trans D.rsp, hdf.trans D.df, D.frame.congr hd, D.live, D.xw⟩

/-- **The exit's run at another machine** of the same memory, RSP and direction flag, the hole
kept. -/
theorem DroppingH.congr (D : DroppingH rt Sc R σ EW X me d σ' m) {m' : MachineData}
    (hd : m'.dmem = m.dmem) (hr : rspOf m' = rspOf m) (hdf : m'.df = m.df) :
    DroppingH rt Sc R σ EW X me d σ' m' :=
  ⟨D.toDropping.congr hd hr hdf, fun p hp hn ↦ by rw [hd]; exact D.hole p hp hn⟩

/-- `free`'s GOT slot holds its address. -/
theorem Dropping.got (D : Dropping rt Sc R σ EW X me d σ' m) :
    WordAt m.dmem (gotAddr "free") 8 (Kraken.label! "free").toBitVec.toNat ∧
      NoWrap (gotAddr "free") 8 :=
  let h := D.frame.rtAt.2.2.1 "free" (by decide)
  ⟨h.1, h.2.1⟩

/-- `free`'s GOT slot is apart from the frame. -/
theorem Dropping.got_frame (D : Dropping rt Sc R σ EW X me d σ' m) (B : Base rt Sc F R σ bl me) :
    Apart (gotAddr "free") 8 (R - 8#64) F :=
  apart_of_forall D.got.2 B.frameNoWrap (by decide) (by have := B.frameLe; omega) fun j hj ↦
    B.frameGot "free" (by decide) j hj

/-- The frame is data memory at `m`. -/
theorem Dropping.frame_mapped (D : Dropping rt Sc R σ EW X me d σ' m) (B : Base rt Sc F R σ bl me)
    (hd : ∀ x ∈ d, x ∈ bl) : Mapped m.dmem (R - 8#64) F := fun i hi ↦
  have hin : InRange (R - 8#64) F (R - 8#64 + BitVec.ofNat 64 i) := NativeRustcX64.inRange_lt hi
  D.frame.kept_at (B.frameMapped i hi) (B.frameOwn _ hin) fun ⟨x, hx, hpx⟩ ↦
    B.frame_not_block hin ⟨x, hd x hx, hpx⟩

/-- `free`'s address, as the exit walk's load of its GOT slot. -/
theorem Dropping.free_got (D : Dropping rt Sc R σ EW X me d σ' m) {ex : List Region}
    {ret : BitVec 64} : (Sym.load 1 0 8).eval (denv F R m ex ret) = (Kraken.label! "free").toBitVec := by
  show (denv F R m ex ret).load 1 0 8 = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show (denv F R m ex ret).base 1 = gotAddr "free" from
    Env.base_eq rfl, show (denv F R m ex ret).mem0 = m.dmem from rfl,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, D.got.1.2]
  simp

/-- **The exit's environment is well formed**, its extra regions (at most one) data memory, not
wrapping around, apart from the frame. -/
theorem Dropping.wf (D : Dropping rt Sc R σ EW X me d σ' m) (B : Base rt Sc F R σ bl me)
    (hd : ∀ x ∈ d, x ∈ bl) {ex : List Region} {ret : BitVec 64} (hlen : ex.length ≤ 1)
    (hex : ∀ e ∈ ex, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2 ∧ Apart (R - 8#64) F e.1 e.2) :
    (denv F R m ex ret).WFRo := by
  refine Env.wf_of_ro (LoopEnv.allOf_forall fun e he ↦ ?_)
    fun r r' b b' n n' hro hne hb hb' ↦ ?_
  · change e ∈ (R - 8#64, F) :: (gotAddr "free", 8) :: ex at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨D.frame_mapped B hd, B.frameNoWrap⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨D.got.1.1, D.got.2⟩
    · exact ⟨(hex e he).1, (hex e he).2.1⟩
  · change ((R - 8#64, F) :: (gotAddr "free", 8) :: ex)[r]? = some (b, n) at hb
    change ((R - 8#64, F) :: (gotAddr "free", 8) :: ex)[r']? = some (b', n') at hb'
    change r ∉ [1, 2] at hro
    rcases r with _ | _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      rcases r' with _ | _ | r'
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        cases hb
        exact ProverX64V3Clmul.KeccakGkr.apart_symm (D.got_frame B)
      · simp only [List.getElem?_cons_succ] at hb'
        cases hb
        exact (hex _ (List.mem_of_getElem? hb')).2.2
    · simp at hro
    · simp at hro
    · simp only [List.getElem?_cons_succ] at hb
      rw [List.getElem?_eq_none (by omega)] at hb
      cases hb

omit [Kraken.Labels] in
/-- `R - 8 + 8 = R`. -/
theorem R_sub_add (R : BitVec 64) : R - 8#64 + BitVec.ofInt 64 8 = R := by
  rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- **The exit's state at `m`** (`exitS`), given the frame's words `ws`. -/
theorem Dropping.dmatch (D : Dropping rt Sc R σ EW X me d σ' m) {ret : BitVec 64} {ws : List Write}
    (hws : ∀ w ∈ ws, ∀ i < w.n,
      m.dmem.get? ((denv F R m [] ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (denv F R m [] ret)) i)) :
    Match (denv F R m [] ret) (exitS F ws) m :=
  { match_ofMachine_ro (m := m) (vars := fun _ ↦ 0) (ret := ret) (ro := [1, 2])
      (sregions := [F, 8]) (bounds := []) (aliases := [])
      (known := [(.rsp, .ptr 0 8)]) (labels := [(gotLabel "free", 1)])
      (LoopEnv.regionsOk_snd [(R - 8#64, F), (gotAddr "free", 8)])
      ⟨(D.rsp.trans (R_sub_add R).symm).trans
        (by show _ = (denv F R m [] ret).base 0 + BitVec.ofInt 64 8; rfl), trivial⟩
      ⟨rfl, trivial⟩ trivial trivial with known := hws }

/-- RSP at a leaf whose RSP is `.ptr 0 8`: `R`. -/
theorem denv_rsp {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 0 8).eval (denv F R m ex ret) = R := by
  show (denv F R m ex ret).base 0 + BitVec.ofInt 64 8 = R
  rw [show (denv F R m ex ret).base 0 = R - 8#64 from Env.base_eq rfl]
  exact R_sub_add R

/-- **A leaf that wrote nothing**, RSP `R`: the exit's run at it, the hole kept. -/
theorem DroppingH.of_leaf (D : DroppingH rt Sc R σ EW X me d σ' m) {ex : List Region}
    {ret : BitVec 64} (hwf : (denv F R m ex ret).WFRo) {lf : Leaf} {sp : LSpec} (his : LeafIs lf sp)
    {m' : MachineData} (hm' : Match (denv F R m ex ret) lf.S m') (hmem : sp.mem = [])
    (hrsp : (.rsp, .ptr 0 8) ∈ sp.regs) : DroppingH rt Sc R σ EW X me d σ' m' :=
  D.congr (hm'.dmem_eq_ro hwf (his.2.2.1.trans hmem))
    ((his.reg hm' hrsp).trans (denv_rsp.trans D.rsp.symm)) hm'.df

end

/-! ## A call of `free` -/

public section

variable [Host] {rt : Runtime} {Sc F : Nat} {R : BitVec 64} {σ σ' : RtState}
  {bl d : List Region} {me m : MachineData} {EW X : BitVec 64 → Prop}

/-- **A walk's leaf that calls `free`** (through `t`, which holds its address), its only write the
call's return address, RDI a live block of the loop's: `free` takes it back and returns past the
call, RSP `R`, the callee-saved registers as at the leaf, in `Dropping` with the block given
back. -/
theorem Dropping.free_leaf (hfree : FreeSpec rt Sc) (B : Base rt Sc F R σ bl me)
    (D : Dropping rt Sc R σ EW X me d σ' m) (hd : ∀ x ∈ d, x ∈ bl) {ex : List Region}
    {ret : BitVec 64} (hwf : (denv F R m ex ret).WFRo) {lf : Leaf} {k i : Nat} {st : MachineState}
    (hl : lf.Holds (denv F R m ex ret) k st) {t : Sym} (hstop : lf.stop = .callAt t i)
    (ht : t.eval (denv F R m ex ret) = (Kraken.label! "free").toBitVec)
    (hmem : lf.S.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {x : Sym} (hrdi : lf.S.reg .rdi = some x) {b : Region}
    (hx : x.eval (denv F R m ex ret) = b.1) (hbl : b ∈ bl) (hlive : b ∈ σ'.live)
    {Q : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + i) → Dropping rt Sc R σ EW X me (d ++ [b]) σ'' st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      HoleKept m st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  obtain ⟨hR1, hR2⟩ := B.R_bounds
  have hb0 : (denv F R m ex ret).base 0 = R - 8#64 := Env.base_eq rfl
  have hrsp1 : rspOf st.data = R - 8#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (denv F R m ex ret).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st.data .rdi = b.1 := (hm.regs .rdi _ hrdi).trans hx
  have hR8 : (R - 8#64).toNat = R.toNat - 8 := B.R8
  have hso : SameOutside m.dmem st.data.dmem (InRange (R - 8#64) 8) := fun q hq ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ ↦ hq (by
      rw [hmem, List.mem_singleton] at hw
      subst hw
      change ((R - 8#64, F) :: (gotAddr "free", 8) :: ex)[0]? = some (b', sz) at hb'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'
      have hb1 : b' = R - 8#64 := (congrArg Prod.fst hb').symm
      subst hb1
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8]
      change (R - 8#64).toNat + 0 ≤ q.toNat at h1
      change q.toNat < (R - 8#64).toNat + 0 + 8 at h2
      omega)
  have hpre : RtPre rt (Sc + 8) σ' m := D.rtPre B hd
  have hk : Kept m.dmem st.data.dmem := hm.kept_ro hwf
  have hpre2 : RtPre rt Sc σ' st.data :=
    ProverX64V3Clmul.Runtime.RtPre.of_push (j := 8) hpre (by rw [hrsp1, D.rsp]) hk
      (by rw [D.rsp]; exact hso)
  have hf1 : Frame rt σ' σ' (InRange (R - 8#64) 8) (fun _ ↦ False) m st.data :=
    ProverX64V3Clmul.KeccakGkr.Frame.of_writes hpre hk hso fun q hq ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8] at hq
      rw [scratchRet_iff (by rw [D.rsp]; omega) (by rw [D.rsp]; omega), D.rsp]
      omega
  have hpcf : st.pc = Kraken.label! "free" := by rw [hpc.1, ht]; simp
  have hoff : ∀ i < b.2, ¬ scratchRet st.data Sc (reg st.data .rdi + BitVec.ofNat 64 i) := fun i hi hs ↦ by
    refine B.block_not_cs hbl (p := b.1 + BitVec.ofNat 64 i) (NativeRustcX64.inRange_lt hi) ?_
    unfold scratchRet at hs
    rw [hrdi1, hrsp1, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] at hs
    exact hs
  refine free_call_off (n := b.2) hfree hpcf hpre2 (hm.df.trans D.df) (by rw [hrdi1]; exact hlive) hoff
    fun st' σ'' hpc' hrsp' hsv hdf' hf hl' hhk ↦
      cont st' σ'' (hpc'.trans hpc.2) ⟨?_, hdf', ?_, ?_, D.xw⟩ hsv
        ((HoleKept.of_sameOutside hso fun q hq ↦ hpre.1.isSome_of_scratch (S' := 8) (by omega)
          (by unfold scratch; rw [D.rsp]; exact hq)).trans hhk)
  · rw [hrsp', hrsp1]
    exact BitVec.sub_add_cancel _ _
  · refine (D.frame.trans (hf1.trans hf)).mono (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rcases hq with hq | hq | hq
      · exact hq
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8] at hq
        exact .inl (B.cs_iff.mpr (by omega))
      · rw [scratch_iff (by rw [hrsp1, hR8]; omega), hrsp1, hR8] at hq
        exact .inl (B.cs_iff.mpr (by omega))
    · rcases hq with hq | hq | hq
      · exact ProverX64V3Clmul.KeccakGkr.InBlocks.concat (.inl hq)
      · exact hq.elim
      · rw [hrdi1] at hq
        exact ProverX64V3Clmul.KeccakGkr.InBlocks.concat (.inr hq)
  · rw [hl', hrdi1, D.live, eraseAll_concat]

/-- **`Dropping.free_leaf`, the hole kept**: the leaf's write is to the stack, `free`'s post leaves
the hole alone. -/
theorem DroppingH.free_leaf (hfree : FreeSpec rt Sc) (B : Base rt Sc F R σ bl me)
    (D : DroppingH rt Sc R σ EW X me d σ' m) (hd : ∀ x ∈ d, x ∈ bl) {ex : List Region}
    {ret : BitVec 64} (hwf : (denv F R m ex ret).WFRo) {lf : Leaf} {k i : Nat} {st : MachineState}
    (hl : lf.Holds (denv F R m ex ret) k st) {t : Sym} (hstop : lf.stop = .callAt t i)
    (ht : t.eval (denv F R m ex ret) = (Kraken.label! "free").toBitVec)
    (hmem : lf.S.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {x : Sym} (hrdi : lf.S.reg .rdi = some x) {b : Region}
    (hx : x.eval (denv F R m ex ret) = b.1) (hbl : b ∈ bl) (hlive : b ∈ σ'.live)
    {Q : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + i) →
      DroppingH rt Sc R σ EW X me (d ++ [b]) σ'' st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st :=
  D.toDropping.free_leaf hfree B hd hwf hl hstop ht hmem hrsp hrdi hx hbl hlive
    fun st' σ'' hpc' D' hsv hhk ↦ cont st' σ'' hpc' ⟨D', D.hole.trans hhk⟩ hsv

end

/-! ## Memory along the exit's run -/

public section

variable [Kraken.Labels] {rt : Runtime} {Sc F : Nat} {R : BitVec 64} {σ σ' : RtState}
  {bl d : List Region} {me m : MachineData} {EW X : BitVec 64 → Prop}

/-- **A frame byte at or above `R` the exit has not written** keeps its value along the exit's
run. -/
theorem Dropping.frame_eq (D : Dropping rt Sc R σ EW X me d σ' m) (B : Base rt Sc F R σ bl me)
    (hd : ∀ x ∈ d, x ∈ bl) {p : BitVec 64} (hp : InRange (R - 8#64) F p) (hR : R.toNat ≤ p.toNat)
    (hX : ¬ X p) : m.dmem.get? p = me.dmem.get? p := by
  refine D.get_eq (B.frameOwn p hp) (B.frame_not_cs hR) hX
    (fun ⟨x, hx, hpx⟩ ↦ B.frame_not_block hp ⟨x, hd x hx, hpx⟩) ?_
  have := B.frameMapped (p - (R - 8#64)).toNat hp
  rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this

/-- **A slot's word** (`R + o`) keeps its value along the exit's run. -/
theorem Dropping.slot (D : Dropping rt Sc R σ EW X me d σ' m) (B : Base rt Sc F R σ bl me)
    (hd : ∀ x ∈ d, x ∈ bl) {o n v : Nat} (hon : o + n + 8 ≤ F)
    (hw : WordAt me.dmem (R + BitVec.ofNat 64 o) n v)
    (hX : ∀ i < n, ¬ X (R + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    WordAt m.dmem (R + BitVec.ofNat 64 o) n v := by
  refine hw.of_agree fun i hi ↦ ?_
  obtain ⟨ht, hf⟩ := B.slot_byte (o := o) (i := i) (by omega)
  exact D.frame_eq B hd hf (by rw [ht]; omega) (hX i hi)

/-- A frame slot's word, as the exit walk's load from region 0. -/
theorem denv_load_slot {ex : List Region} {ret : BitVec 64} {o n v : Nat}
    (h : WordAt m.dmem (R + BitVec.ofNat 64 o) n v) :
    (Sym.load 0 (o + 8) n).eval (denv F R m ex ret) = BitVec.ofNat 64 v := by
  show (denv F R m ex ret).load 0 (o + 8) n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf,
    show (denv F R m ex ret).base 0 = R - 8#64 from Env.base_eq rfl, ← h.2]
  congr 2
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- A slot's word at `me`, as the exit's load at `m`. -/
theorem Dropping.load_slot (D : Dropping rt Sc R σ EW NoX me d σ' m) (B : Base rt Sc F R σ bl me)
    (hd : ∀ x ∈ d, x ∈ bl) {o n v : Nat} (hon : o + n + 8 ≤ F)
    (hw : WordAt me.dmem (R + BitVec.ofNat 64 o) n v) {ex : List Region} {ret : BitVec 64} :
    (Sym.load 0 (o + 8) n).eval (denv F R m ex ret) = BitVec.ofNat 64 v :=
  denv_load_slot (D.slot B hd hon hw fun _ _ h ↦ h)

end

end ProverX64V3Clmul.Execute.Ends
