module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Model
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Keep
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.LoopWalks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.PutWalks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.PutRun
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Call
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's put: the head to `put` done

At the loop's head after `j` words (`HeadW`) an iteration's `put` is a `PutKit` piece (`XI`: the
handler's context at the head's machine, the cell `base + j`, `place_value`'s word `j`, the loop's
ghosts `loopEx`):

- `PAt.sub_facts`: a sub-range of a temporary block is data memory apart from the frame, the
  segment and the callees' outer memory;
- `head_at`: the head's machine is at the cut `head` (region 2 the cells' block, region 3 the word
  `j`);
- `head_run`: the head's walk (no words left: dead), `ensure` (`PutKit.ens_leaf`), then the copy's
  run (`Unplaced.run_ensK`, its panic dead) to `put` done at `exit`, or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx gE Gh PF PN PX AtP ExOk LPre usedS)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced (wrun Paged)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

@[expose] public section

/-- The loop's ghosts at iteration `j` of `n`: `j`, `4 n`, the cells' block, the word `j`'s
address, the words left in bytes, the words' pointer and capacity, the prior words' block, `n`. -/
def loopEx (j n : Nat) (cp pp : BitVec 64) (hv : VecHdr) : List (Nat × BitVec 64) :=
  [(50, BitVec.ofNat 64 j), (51, BitVec.ofNat 64 (4 * n)), (52, cp),
    (54, hv.ptr + BitVec.ofNat 64 (16 * j)), (56, BitVec.ofNat 64 (16 * (n - j))),
    (57, hv.ptr), (58, hv.cap), (59, pp), (61, BitVec.ofNat 64 n)]

/-- **An iteration's `put` piece** at the head's machine `m`: the cell `base + j`, the word
`wv ws j`. -/
abbrev XI (c : OpCtx) (σ1 : RtState) (h1 : SegHdrs) (sj : SegMem GPow) (tb1 : Option GPowHdr)
    (m : MachineData) (base j : Nat) (ws : List (K × K)) (cp pp : BitVec 64) (hv : VecHdr) :
    PCtx :=
  ⟨zAt c σ1 h1 sj tb1 m, base + j, wv ws j, loopEx j ws.length cp pp hv⟩

/-- The frame ranges an iteration's `put` writes: the word's address and its second lane at
`24(%rsp)`, `32`, its first lane at `48`, the words left at `64`, the word at `528`. -/
def fr : List (Nat × Nat) := [(24, 16), (48, 8), (64, 8), (528, 24)]

/-- The temporary blocks from `place_value` on. -/
abbrev tBlocks (cc : Fin 8) (cp pp : BitVec 64) (hv : VecHdr) : List Region :=
  cpBlocks cc cp pp ++ hv.block 16

/-- **At the loop's head after `j` words**, at `m`: the placed write's state at the machine `sj`
holding the three blocks; the frees' words, the words' capacity and pointer at `512`, `160`; the
cells and the words in their blocks; RAX the word `j`'s address, RCX the words left in bytes,
R13 `4 j`, RBP `4 n`, RBX the segment; the row's words `v`. -/
structure HeadW [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (lanes : KeccakState) (cc : Fin 8) (base : Nat) (ws : List (K × K))
    (v : RowV) (sj : SegMem GPow) (j : Nat) (σ1 : RtState) (h1 : SegHdrs) (tb1 : Option GPowHdr)
    (hk' : VecHdr) (cp pp : BitVec 64) (hv : VecHdr) (m : MachineData) : Prop where
  pat : PAt c la hk ks lanes σ1 h1 sj tb1 hk' (tBlocks cc cp pp hv) m
  hdrs : Hdrs c cc cp pp m.dmem
  capW : WordAt m.dmem (c.R + 512#64) 8 hv.cap.toNat
  ptrW : WordAt m.dmem (c.R + 160#64) 8 hv.ptr.toNat
  cells : CellsW cc base cp m.dmem
  words : LimbsAt m.dmem hv.ptr ws
  len : ws.length = placedCells cc
  cap : placedCells cc ≤ hv.cap.toNat
  lt : j < placedCells cc
  rax : reg m .rax = hv.ptr + BitVec.ofNat 64 (16 * j)
  rcx : reg m .rcx = BitVec.ofNat 64 (16 * (placedCells cc - j))
  r13 : reg m .r13 = BitVec.ofNat 64 (4 * j)
  rbp : reg m .rbp = BitVec.ofNat 64 (4 * placedCells cc)
  rbx : reg m .rbx = c.sa
  room : base + placedCells cc ≤ maxCells
  rowP : RowP c m.dmem v

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {m : MachineData}

/-- **A sub-range of a temporary block** at `m`: data memory, not wrapping, apart from the frame
and the segment, none of it the callees' outer memory nor the rows' blocks. -/
theorem sub_facts (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {b : Region} (hb : b ∈ T)
    {o len : Nat} (hol : o + len ≤ b.2) (hlen : 0 < len) :
    Mapped m.dmem (b.1 + BitVec.ofNat 64 o) len ∧ NoWrap (b.1 + BitVec.ofNat 64 o) len ∧
      Apart (b.1 + BitVec.ofNat 64 o) len (c.R - 8#64) 2808 ∧
      Apart (b.1 + BitVec.ofNat 64 o) len c.sa 272 ∧
      (∀ i < len, ¬ Out (zAt c σ1 h1 s tb1 m) (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      ∀ i < len, ¬ InRegions (rowBlocks c.rs) (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hbL := mem_L_of_T (la := la) (hk' := hk') hb
  obtain ⟨hmap, hnw, -⟩ := M.mapped b hbL
  have hnw' := (RowKit.nw_sub hnw hol hlen).1
  have hin : ∀ i < len, InRange b.1 b.2 (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi ↦ inRange_of_off hnw hol (inRange_off0 hi)
  have hsub : ∀ {x : BitVec 64} {n : Nat}, Apart b.1 b.2 x n →
      Apart (b.1 + BitVec.ofNat 64 o) len x n := fun h ↦ RowKit.apart_sub hnw hol hlen h
  refine ⟨ProverX64V3Clmul.Execute.SegWalk.Arith.Put.mapped_sub hmap hol, hnw',
    hsub (M.off.frame b hbL), hsub (M.off.seg b hbL _ List.mem_cons_self), ?_, ?_⟩
  · refine FrameAddress.not_out M.hframe hnw' (fun i hi ho ↦ M.off.notOwned _ ⟨b, hbL, hin i hi⟩ ho)
      ?_ (fun r hr ↦ hsub (M.off.seg b hbL r (by
        rcases List.mem_append.1 hr with h | h <;> simp [segRegions, h]))) (fun r hr ↦ ?_)
    · have := hsub (M.off.stack b hbL)
      show Apart _ _ (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S
      unfold Apart at this ⊢
      omega
    · rw [List.mem_singleton.1 hr]
      obtain ⟨h1', h2'⟩ := M.off.table b hbL
      exact ⟨hsub h1', fun x hx q hq ↦ hsub (h2' x hx q hq)⟩
  · rintro i hi ⟨r, hr, hpr⟩
    exact not_inRange_of_apart' hnw (M.rows.live r hr).2.2
      (M.tempsApart b hb r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) (hin i hi) hpr

omit [Host] in
/-- The words' block when the capacity holds `n ≥ 2` words. -/
theorem block_eq {hv : VecHdr} (h : 2 ≤ hv.cap.toNat) :
    hv.block 16 = [(hv.ptr, 16 * hv.cap.toNat)] := by
  have : hv.cap ≠ 0 := fun h0 ↦ by rw [h0] at h; simp at h
  simp only [VecHdr.block, this, ↓reduceIte]

omit [Host] in
/-- The loop's ghosts are numbered from `50`, each once. -/
theorem exOk {X : PCtx} {j n : Nat} {cp pp : BitVec 64} {hv : VecHdr}
    (hex : X.ex = loopEx j n cp pp hv) : ExOk X := by
  intro p hp
  rw [hex] at hp ⊢
  simp only [loopEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

omit [Host] in
/-- **The loop's ghosts** among a cut's. -/
theorem loopGh {X : PCtx} {j n : Nat} {cp pp : BitVec 64} {hv : VecHdr}
    (hex : X.ex = loopEx j n cp pp hv) {g : Nat → BitVec 64} (hg : Gh X g) :
    g 50 = BitVec.ofNat 64 j ∧ g 51 = BitVec.ofNat 64 (4 * n) ∧ g 52 = cp ∧
      g 54 = hv.ptr + BitVec.ofNat 64 (16 * j) ∧ g 56 = BitVec.ofNat 64 (16 * (n - j)) ∧
      g 57 = hv.ptr ∧ g 58 = hv.cap ∧ g 59 = pp ∧ g 61 = BitVec.ofNat 64 n := by
  have e : ∀ p ∈ loopEx j n cp pp hv, g p.1 = p.2 := fun p hp ↦ hg.ex p (by rw [hex]; exact hp)
  exact ⟨e _ (.head _), e _ (.tail _ (.head _)), e _ (.tail _ (.tail _ (.head _))),
    e _ (.tail _ (.tail _ (.tail _ (.head _)))),
    e _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    e _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    e _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
    e _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
    e _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.head _)))))))))⟩

omit [Host] in
/-- `4 j` as the code forms it, `j < 2^62`. -/
theorem r13_eval [Kraken.Labels] {env : Env} {j : Nat} (h50 : env.vars 50 = BitVec.ofNat 64 j) :
    r13S.eval env = BitVec.ofNat 64 (4 * j) := by
  show BinOp.apply .mul .W64 (env.vars 50) (BitVec.ofNat 64 4) = _
  rw [h50]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

variable {cc : Fin 8} {base : Nat} {ws : List (K × K)} {sj : SegMem GPow} {j : Nat}
  {cp pp : BitVec 64} {hv : VecHdr} {v : RowV}

/-- **The head's machine is at the cut `head`.** -/
theorem head_at (W : HeadW c la hk ks lanes cc base ws v sj j σ1 h1 tb1 hk' cp pp hv m) :
    At2 k m 8 (Out (zAt c σ1 h1 sj tb1 m)) NoH head
      (PF (XI c σ1 h1 sj tb1 m base j ws cp pp hv) fr sj fun _ ↦ True)
      (gE (XI c σ1 h1 sj tb1 m base j ws cp pp hv)) ⟨m, Host.addrOf (k + 7965)⟩ := by
  set X := XI c σ1 h1 sj tb1 m base j ws cp pp hv with hX
  have M := W.pat
  have H : HFrame X.d := M.hframe
  have hex : ExOk X := exOk rfl
  have hg : Gh X (gE X) := PutKit.gE_gh H hex
  obtain ⟨h50, h51, h52, h54, h56, h57, h58, h59, h61⟩ := loopGh (X := X) rfl hg
  have hn23 := placedCells_le cc
  have hlt := W.lt
  have hlen := W.len
  have hcap := W.cap
  have hcap2 : 2 ≤ hv.cap.toNat := by omega
  -- the two temporary regions
  have hcpT : (cp, 16) ∈ tBlocks cc cp pp hv := List.mem_append_left _ List.mem_cons_self
  have hwT : (hv.ptr, 16 * hv.cap.toNat) ∈ tBlocks cc cp pp hv :=
    List.mem_append_right _ (by rw [block_eq hcap2]; exact List.mem_singleton_self _)
  obtain ⟨cM, cN, cF, cS, cO, -⟩ := sub_facts M hcpT (o := 0) (len := 16) (by simp) (by decide)
  obtain ⟨wM, wN, wF, wS, wO, -⟩ := sub_facts M hwT (o := 16 * j) (len := 16)
    (by show 16 * j + 16 ≤ 16 * hv.cap.toNat; omega) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at cM cN cF cS cO
  have hCW : Apart cp 16 (hv.ptr + BitVec.ofNat 64 (16 * j)) 16 := by
    have hap := ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.pairwise_apart' M.tempsDisj.2
      hcpT hwT
      (fun h ↦ by have := congrArg Prod.snd h; simp at this; omega)
    have hnwW := (M.mapped _ (mem_L_of_T (la := la) (hk' := hk') hwT)).2.1
    exact (RowKit.apart_sub hnwW (show 16 * j + 16 ≤ 16 * hv.cap.toNat by omega) (by decide)
      hap.symm).symm
  have hreg := PutKit.regions_eq (k := k) (B := head) (rest := [(52, 16), (54, 16)]) rfl hg
    (d := m)
  simp only [List.map_cons, List.map_nil, h52, h54] at hreg
  obtain ⟨hFm, hSm, hFS⟩ := PutKit.fs_ok H H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
  have hb0 : (head.envAt k (gE X) m).base 0 = c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (head.envAt k (gE X) m).base 1 = c.sa := Env.base_eq (by rw [hreg]; rfl)
  have hb2 : (head.envAt k (gE X) m).base 2 = cp := Env.base_eq (by rw [hreg]; rfl)
  have hb3 : (head.envAt k (gE X) m).base 3 = hv.ptr + BitVec.ofNat 64 (16 * j) :=
    Env.base_eq (by rw [hreg]; rfl)
  have hS := H.on.held.full
  refine ⟨rfl, PutKit.gE_fixed (X := X), ?_, ?_, fun _ h ↦ h, fun _ _ ↦ rfl, ?_,
    fun r hr ↦ (by cases hr), ⟨hg, M.df, PutKit.stepped_refl H⟩⟩
  · -- well formed
    refine Env.wf_of_ro (by rw [hreg]; exact ⟨hFm, hSm, ⟨cM, cN⟩, ⟨wM, wN⟩, trivial⟩) ?_
    intro i i' b b' n n' _ hne e1 e2
    rw [hreg] at e1 e2
    have hi : i < 4 := (List.getElem?_eq_some_iff.mp e1).1
    have hi' : i' < 4 := (List.getElem?_eq_some_iff.mp e2).1
    interval_cases i <;> interval_cases i' <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at e1 e2 <;> obtain ⟨rfl, rfl⟩ := e1 <;> obtain ⟨rfl, rfl⟩ := e2
    all_goals first
      | exact absurd rfl hne | exact hFS | exact hFS.symm | exact cF.symm | exact cF
      | exact cS.symm | exact cS | exact wF.symm | exact wF | exact wS.symm | exact wS
      | exact hCW | exact hCW.symm
  · -- the registers, the words, the bound
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
    · simp only [head, loopRegs, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show rspOf m = (head.envAt k _ m).base 0 + BitVec.ofInt 64 8
        rw [hb0, M.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show reg m .rax = (head.envAt k _ m).base 3 + BitVec.ofInt 64 0
        rw [hb3, W.rax, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · show reg m .rcx = gE X 56
        rw [h56, W.rcx, hlen]
      · show reg m .r13 = r13S.eval (head.envAt k (gE X) m)
        rw [r13_eval (show (head.envAt k (gE X) m).vars 50 = BitVec.ofNat 64 j from h50), W.r13]
      · show reg m .rbp = gE X 51
        rw [h51, W.rbp, hlen]
      · show reg m .rbx = (head.envAt k _ m).base 1 + BitVec.ofInt 64 0
        rw [hb1, W.rbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
    · change m.dmem.get? ((head.envAt k _ m).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
        some (Sym.byteOf (w'.v.eval (head.envAt k _ m)) i)
      simp only [head, keepWords, segWords, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> dsimp only at hi ⊢
      · rw [hb0]
        refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)) ?_ i hi
        show ((head.envAt k _ m).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · rw [hb0]; exact known_of_wordAt (FrameAddress.frameW W.hdrs.cellsCap) rfl i hi
      · rw [hb0]
        exact known_of_wordAt (FrameAddress.frameW W.hdrs.priorP)
          (by show (gE X 59).toNat = _; rw [h59]) i hi
      · rw [hb0]
        exact known_of_wordAt (FrameAddress.frameW W.ptrW)
          (by show (gE X 57).toNat = _; rw [h57]) i hi
      · rw [hb0]
        exact known_of_wordAt (FrameAddress.frameW W.hdrs.priorCap)
          (by show (gE X 61).toNat = _; rw [h61, hlen]
              exact toNat_ofNat_lt (by omega)) i hi
      · rw [hb0]
        exact known_of_wordAt (FrameAddress.frameW W.capW)
          (by show (gE X 58).toNat = _; rw [h58]) i hi
      · rw [hb0]
        exact known_of_wordAt (FrameAddress.frameW W.hdrs.cellsP)
          (by show ((head.envAt k _ m).base 2 + BitVec.ofInt 64 0).toNat = _
              rw [hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]) i hi
      · rw [hb1]
        exact known_of_wordAt hS.seg.used
          (by show (gE X 44).toNat = _; rw [hg.used]
              exact toNat_ofNat_of_wordAt hS.seg.used le_rfl) i hi
      · rw [hb1]
        exact known_of_wordAt hS.seg.own.1
          (by show (gE X 40).toNat = _; rw [hg.own0]
              exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) i hi
      · rw [hb1]
        exact known_of_wordAt hS.seg.own.2.1
          (by show (gE X 41).toNat = _; rw [hg.own1]
              exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) i hi
      · rw [hb1]
        exact known_of_wordAt hS.seg.own.2.2.1
          (by show (gE X 42).toNat = _; rw [hg.own2]
              exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) i hi
      · rw [hb1]
        exact known_of_wordAt hS.seg.own.2.2.2
          (by show (gE X 43).toNat = _; rw [hg.own3]
              exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) i hi
      · rw [hb1]
        exact known_of_wordAt hS.pages.1 (by show (gE X 45).toNat = _; rw [hg.pgt]) i hi
      · rw [hb1]
        exact known_of_wordAt hS.pages.2
          (by show (gE X 46).toNat = _; rw [hg.n]
              exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl) i hi
    · simp only [head, List.mem_singleton] at hp
      subst hp
      show (gE X 50).toNat < 3
      rw [h50, toNat_ofNat_lt (by omega)]
      omega
  · -- the regions off the callees' outer memory
    intro r b n hr _
    have hr' : (head.envAt k (gE X) m).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact FrameAddress.out_frame H
    · exact FrameAddress.out_seg H
    · exact cO
    · exact wO

omit [Host] in
/-- A loaded `u64` of a known word, a lane's bits. -/
theorem lane_load [Kraken.Labels] {env : Env} {r o : Nat} {b : BitVec 64} (hb : env.base r = b)
    {x : UInt64} (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) 8 x.toNat) :
    (Sym.load r o 8).eval env = x.toBitVec :=
  (ProverX64V3Clmul.Execute.SegWalk.Arith.Put.load_word hb h).trans
    (ProverX64V3Clmul.Execute.SegWalk.Arith.Put.lane_eval x)

omit [Host] in
/-- **The cell `j`** as the head loads it, the `u32` at `4 j` in the cells' block. -/
theorem cellX_eval [Kraken.Labels] {env : Env} {b : BitVec 64} (hb : env.base 2 = b) {j v : Nat}
    (h50 : env.vars 50 = BitVec.ofNat 64 j) (hj : j < 4)
    (hw : WordAt env.mem0 (b + BitVec.ofNat 64 (4 * j)) 4 v) :
    cellX.eval env = BitVec.ofNat 64 v := by
  have hi : (r13S.eval env).toNat = 4 * j := by
    rw [r13_eval h50, toNat_ofNat_lt (by omega)]
  show env.load 2 (0 + (r13S.eval env).toNat) 4 = _
  rw [hi, Nat.zero_add]
  exact ProverX64V3Clmul.Execute.SegWalk.Arith.Put.load_word hb hw

/-- **From the head, `put(base + j, wv j)` done at `exit`**, or a stop entry: no words left is
dead, the cell and the word loaded, `ensure`, the copy's run (its panic dead, `Paged`). -/
theorem head_run (hp : Under ρ k (RowKit.pctx c σ1 h1 sj tb1 m)) (Cl : SegKeccakCallees ρ c.rt c.S)
    (W : HeadW c la hk ks lanes cc base ws v sj j σ1 h1 tb1 hk' cp pp hv m)
    (hpaged : Paged (XI c σ1 h1 sj tb1 m base j ws cp pp hv)) :
    Eventually ρ.tr (fun st' ↦
      AtP k (XI c σ1 h1 sj tb1 m base j ws cp pp hv) exit
        (PX (XI c σ1 h1 sj tb1 m base j ws cp pp hv) fr) st' ∨ ρ.Stp st')
      ⟨m, Host.addrOf (k + 7965)⟩ := by
  set X := XI c σ1 h1 sj tb1 m base j ws cp pp hv with hX
  have M := W.pat
  have H : HFrame X.d := M.hframe
  have hA := head_at (k := k) W
  have hg : Gh X (gE X) := PutKit.gE_gh H (exOk rfl)
  obtain ⟨h50, -, h52, h54, h56, -, -, -, -⟩ := loopGh (X := X) rfl hg
  have hlt := W.lt
  have hlen := W.len
  have hn23 := placedCells_le cc
  set E := head.envAt k (gE X) m with hE
  have hreg := PutKit.regions_eq (k := k) (B := head) (rest := [(52, 16), (54, 16)]) rfl hg
    (d := m)
  simp only [List.map_cons, List.map_nil, h52, h54] at hreg
  have hb2 : E.base 2 = cp := Env.base_eq (by rw [hreg]; rfl)
  have hb3 : E.base 3 = hv.ptr + BitVec.ofNat 64 (16 * j) := Env.base_eq (by rw [hreg]; rfl)
  have hbase : base + j < 2 ^ 28 := by have := W.room; unfold maxCells at this; omega
  have e56 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 56) (.var 56)) (.lit 0)).eval E =
      false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (gE X 56) (gE X 56)) (BitVec.ofNat 64 0) = _
    rw [h56]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
    rw [ProverX64V3Clmul.Execute.SegWalk.Arith.Put.eq64 (by omega) (by decide)]
    simp only [decide_eq_false_iff_not]
    omega
  have hcp := M.has_temp hp (List.mem_append_left _ (show (cp, 16) ∈ cpBlocks cc cp pp from List.mem_cons_self))
  have hwd := (M.has_temp hp (List.mem_append_right _ (show (hv.ptr, 16 * hv.cap.toNat) ∈ hv.block 16 by
    rw [block_eq (by have := W.cap; omega)]; exact List.mem_singleton_self _))).sub (o := 16 * j) (k := 16) (by have := W.cap; dsimp only; omega)
  refine hp.walk hA (PutKit.cut_in (X := X) hp.ok hp.hin (rest := [(52, 16), (54, 16)]) rfl hg fun j q hq i hi ↦ by
    match j with
    | 0 =>
      obtain rfl : (52, 16) = q := by simpa using hq
      dsimp only at hi ⊢
      rw [h52]
      exact (hcp i hi).imp_right fun h _ ↦ h
    | 1 =>
      obtain rfl : (54, 16) = q := by simpa using hq
      dsimp only at hi ⊢
      rw [h54]
      exact (hwd i hi).imp_right fun h _ ↦ h
    | j + 2 => simp at hq) wH ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨-, hcd, -⟩ := hl
    change CondsOk E _ at hcd
    simp [CondsOk, AllOf, e56] at hcd
  · -- `ensure`, to `ens`
    obtain ⟨hm, -, hpc⟩ := hl
    have LP : LPre X fr [] :=
      { toHFrame := H, ex := exOk rfl, tlt := hbase, frIn := PutKit.frIn_of H (by decide),
        osOk := fun _ h ↦ by cases h }
    have hjw : j < ws.length := by omega
    have hw := W.words j hjw
    have e30 : (Sym.load 3 0 8).eval E = X.v.c0.lane.toBitVec := by
      rw [show X.v.c0 = ws[j].1 from wv_c0 ws hjw]
      refine lane_load hb3 ?_
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hw.1
    have e31 : (Sym.load 3 8 8).eval E = X.v.c1.lane.toBitVec := by
      rw [show X.v.c1 = ws[j].2 from wv_c1 ws hjw]
      refine lane_load hb3 ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hw.2
    have e33 : cellX.eval E = BitVec.ofNat 64 (base + j) :=
      cellX_eval hb2 (show E.vars 50 = _ from h50) (by omega) (W.cells j (by omega))
    have hu : sj.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
    have e47 : (usedS (.bin .add .W64 cellX (.lit 1))).eval E =
        BitVec.ofNat 64 (max sj.seg.used (base + j + 1)) := by
      refine PutKit.usedS_eval (t := base + j) ?_ hg.used (by omega) hu
      show BinOp.apply .add .W64 (cellX.eval E) (BitVec.ofNat 64 1) = _
      rw [e33]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_add]
    have hb2' : (Sym.ptr 2 0).eval E = gE X 52 := by
      show E.base 2 + BitVec.ofInt 64 0 = _
      rw [hb2, h52, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hb3' : (Sym.ptr 3 0).eval E = gE X 54 := by
      show E.base 3 + BitVec.ofInt 64 0 = _
      rw [hb3, h54, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hg' : Gh X (gOf σE E) := by
      refine hg.of_eq (fun i hi ↦ ?_) (exOk rfl)
      by_cases h3 : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 52 ∨ i = 54
      · rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact e30.trans hg.v0.symm
        · exact e31.trans hg.v1.symm
        · exact (show (Sym.lit 0).eval E = X.v.c2.lane.toBitVec from rfl).trans hg.v2.symm
        · exact e33.trans hg.t.symm
        · exact hb2'
        · exact hb3'
      · have h47 : i ≠ 47 := by
          rcases hi with hi | hi
          · intro h; subst h; simp [PutKit.keptGh] at hi
          · omega
        simp only [gOf, sv, σE, List.lookup, beq_eq_false_iff_ne.2 (show i ≠ 30 by omega),
          beq_eq_false_iff_ne.2 (show i ≠ 31 by omega),
          beq_eq_false_iff_ne.2 (show i ≠ 32 by omega),
          beq_eq_false_iff_ne.2 (show i ≠ 33 by omega), beq_eq_false_iff_ne.2 h47,
          beq_eq_false_iff_ne.2 (show i ≠ 52 by omega),
          beq_eq_false_iff_ne.2 (show i ≠ 54 by omega), Option.getD_none]
        rfl
    have hN := PutKit.ens_leaf LP (A := head) (B := ens) (rest := [(52, 16), (54, 16)])
      (limF := limH) rfl rfl ⟨rfl, rfl, rfl⟩ rfl (by simp [ens, mkCut, usedW, putWords]) hA
      (fun h ↦ h) ok_HE.1 ok_HE.2 (by decide) hg' e47 hm hpc
    exact Unplaced.run_ensK (C := cuts) (X := X) hp Cl.over Cl.event Cl.spread LP hpaged cuts_ok
      walks PutKit.LaneSym.v1 (PutKit.LaneSym.zero (wv_c2 ws j)) (fun h ↦ by cases h) hN

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
