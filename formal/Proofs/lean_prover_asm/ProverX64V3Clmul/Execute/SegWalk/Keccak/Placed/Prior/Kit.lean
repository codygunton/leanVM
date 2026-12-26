module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Frame
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Model
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Call

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: the loop's kit

- `LoopAt j`: at the loop's head (7839) before iteration `j`, or at `.LBB520_1329` (7917) after
  the last: `PAt` with the prior words' reads of the first `j` cells, the loop's words (`Words`),
  RBP `n`, RBX the slot `pp + 16 j`, R14 `j`;
- `exOk_of`, `gE_ex`: a piece's own ghosts;
- `pat_frame_kept`, `pat_temp_kept`: a frame byte, a temporary block's byte, across a step of the
  machine that does not write it;
- `ofNat_eq_iff`, `pat_R_add`: numbers.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh ExOk gE gE_gh)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **The loop's state before iteration `j`** (or after the last, `j = n`) at `m`: `PAt` with the
reads of the first `j` cells, the loop's words, RBP `n`, RBX the slot `pp + 16 j`, R14 `j`. -/
structure LoopAt [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (lanes : KeccakState) (cc : Fin 8) (base : Nat) (wr : List Nat × UInt64)
    (s : SegMem GPow) (cp pp : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  pat : ∃ σ1 h1 tb1 hk', PAt c la hk ks lanes σ1 h1 (getRun ((outs cc base).take j) s).2 tb1 hk'
    (cpBlocks cc cp pp) m
  words : Words c lanes cc base wr cp pp (getRun ((outs cc base).take j) s).1 m.dmem
  rbp : reg m .rbp = BitVec.ofNat 64 (placedCells cc)
  rbx : reg m .rbx = pp + BitVec.ofNat 64 (16 * j)
  r14 : reg m .r14 = BitVec.ofNat 64 j

end

public section

/-! ## Own ghosts -/

/-- **A piece's own ghosts**, distinct and from `50`. -/
theorem lookup_of_nodup {β : Type} {l : List (Nat × β)} (hn : (l.map Prod.fst).Nodup)
    {p : Nat × β} (hp : p ∈ l) : l.lookup p.1 = some p.2 := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [List.lookup]
    · have hne : (p.1 == a.1) = false :=
        beq_eq_false_iff_ne.2 fun h ↦ hn.1 (h ▸ List.mem_map_of_mem hp)
      simp only [List.lookup, hne, ih hn.2 hp]

theorem exOk_of {X : PCtx} (hnd : (X.ex.map Prod.fst).Nodup) (h50 : ∀ p ∈ X.ex, 50 ≤ p.1) :
    ExOk X := fun p hp ↦ ⟨h50 p hp, lookup_of_nodup hnd hp⟩

variable [Host] in
/-- **An own ghost's value at the entry.** -/
theorem gE_ex {X : PCtx} (H : HFrame X.d) (hex : ExOk X) {j : Nat} {v : BitVec 64}
    (hp : (j, v) ∈ X.ex) : gE X j = v :=
  (gE_gh H hex).ex _ hp

/-! ## Numbers -/

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [FrameAddress.toNat_ofNat_lt ha, FrameAddress.toNat_ofNat_lt hb] at this
  · rintro rfl; rfl

theorem ofNat_add_one (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_add]

/-! ## Bytes a step keeps -/

variable [Host] {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 σ2 : RtState} {h1 h2 : SegHdrs}
  {s s' : SegMem GPow} {tb1 tb2 : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}

/-- `R + i` as a number, inside the frame. -/
theorem pat_R_add (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {i : Nat} (hi : i < 2800) :
    (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := by
  obtain ⟨-, htop, -⟩ := pat_nums M
  exact toNat_add_of_lt (by omega)

/-- `R + i`, `i < 2800`, is a frame byte. -/
theorem pat_R_frame (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {i : Nat} (hi : i < 2800) :
    InRange (frameReg c.R).1 (frameReg c.R).2 (c.R + BitVec.ofNat 64 i) :=
  (pat_inFrame M).2 (by rw [pat_R_add M (by omega)]; omega)

/-- **A frame byte a step of the machine does not write is kept.** -/
theorem pat_frame_kept (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    (hs : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s' tb2 m m')
    {p : BitVec 64} (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hW : ¬ W p) :
    m'.dmem.get? p = m.dmem.get? p := by
  have H := M.on.held
  have F := M.frame
  have hnw := F.noWrap
  have hT := F.table _ List.mem_cons_self
  refine hs.byte_kept H (mapped_byte F.mapped hp) (F.notOwned p ⟨_, List.mem_singleton_self _, hp⟩)
    (fun r hr hpr ↦ not_inRange_of_apart' hnw (H.disj.1 r hr) (F.seg r hr) hp hpr)
    (not_inRange_of_apart' hnw H.table.2.1 hT.1 hp)
    (fun x hx ⟨q, hq, hpq⟩ ↦ ?_) hW
  have ht := H.table
  rw [hx] at ht
  exact not_inRange_of_apart' hnw (ht.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq))
    (hT.2 x hx q hq) hp hpq

/-- **A temporary block's byte a step of the machine does not write is kept.** -/
theorem pat_temp_kept (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    (hs : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s' tb2 m m')
    (hW : ∀ p, W p → c.W p) {b : Region} (hb : b ∈ T) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    m'.dmem.get? p = m.dmem.get? p :=
  (BlocksOff.of_step hs M.on.held M.off M.mapped
    fun _ hb' _ hp' hw ↦ M.not_W hb' hp' (hW _ hw)).2 b (List.mem_append_right _ hb) p hp

omit [Host] in
/-- The cells' block is a temporary block. -/
theorem cp_mem {cc : Fin 8} {cp pp : BitVec 64} : (cp, 16) ∈ cpBlocks cc cp pp := by
  simp [cpBlocks]

omit [Host] in
/-- The prior words' block is a temporary block. -/
theorem pp_mem {cc : Fin 8} {cp pp : BitVec 64} : (pp, 16 * placedCells cc) ∈ cpBlocks cc cp pp := by
  simp [cpBlocks]

/-- The two temporary blocks are apart. -/
theorem pat_cp_pp {cc : Fin 8} {cp pp : BitVec 64}
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' (cpBlocks cc cp pp) m) :
    Apart cp 16 pp (16 * placedCells cc) := by
  have h := M.tempsDisj.2
  rw [cpBlocks, List.pairwise_cons] at h
  exact h.1 _ (List.mem_singleton_self _)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
