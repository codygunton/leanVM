module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Iter
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: an iteration's observe

`head_obs`: from the loop's head (7839, `LoopAt j`), the cell `base + j` into R13 (`wHd`), its
`observe` as a `PutKit` piece over the head (`obs_done`): at 7832 `ObsAt j`, or a stop entry (in
`over` or `grow_one<Event>`). The page-index panics are dead: an own cell lies in the pages
(`Side.ownPaged`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP LPre ExOk gE gE_gh Shape)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {cc : Fin 8} {base : Nat} {wr : List Nat × UInt64} {s : SegMem GPow}
  {cp pp : BitVec 64}

/-- **An iteration's observe**: from the head before iteration `j < n`, at 7832 `ObsAt j`, or a
stop entry. -/
theorem head_obs (hp : KOn ρ k c la)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) (hrm : SegWalk.Room ρ s 4 1) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym
      32 8 c.rt c.S)
    (sd : Side c) (hmax : base + placedCells cc ≤ maxCells) {j : Nat} (hj : j < placedCells cc)
    {m : MachineData} (LA : LoopAt c la hk ks lanes cc base wr s cp pp j m) :
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 7832) ∧ ObsAt c la hk ks lanes cc base wr s cp pp j st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 7839)⟩ := by
  obtain ⟨⟨σ1, h1, tb1, hk', M⟩, W, hrbp, hrbx, hr14⟩ := LA
  set sj := (getRun ((outs cc base).take j) s).2 with hsj
  set X := XP c σ1 h1 sj tb1 m (base + j) (exH cc cp pp j) with hX
  have hn3 := n_le cc
  have HF : HFrame X.d := M.hframe
  have hex : ExOk X := exOk_of (by show ([60, 61, 62, 63] : List Nat).Nodup; decide)
    (fun p hp ↦ by
      simp only [X, XP, exH, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl)
  have hg0 : Gh X (gE X) := gE_gh HF hex
  have e60 : gE X 60 = pp + BitVec.ofNat 64 (16 * j) :=
    gE_ex HF hex (List.mem_of_getElem? (i := 0) rfl)
  have e61 : gE X 61 = BitVec.ofNat 64 j :=
    gE_ex HF hex (List.mem_of_getElem? (i := 1) rfl)
  have e62 : gE X 62 = BitVec.ofNat 64 (placedCells cc) :=
    gE_ex HF hex (List.mem_of_getElem? (i := 2) rfl)
  have e63 : gE X 63 = cp :=
    gE_ex HF hex (List.mem_of_getElem? (i := 3) rfl)
  have htlt : base + j < 2 ^ 28 := by
    have : maxCells = 2 ^ 28 := rfl
    omega
  have L : LPre X fr os :=
    { toHFrame := HF, ex := hex, tlt := htlt, frIn := PutKit.frIn_of HF (by decide),
      osOk := by decide }
  -- The cells' block, region 2 of the head's cut.
  obtain ⟨bm, bnw, bF, bS, bout⟩ := block_facts M (t := base + j) (ex := exH cc cp pp j)
    (b := (cp, 16)) cp_mem (o := 0) (n := 16) (le_refl _) (by decide)
  have e0 : cp + BitVec.ofNat 64 0 = cp := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  simp only [e0] at bm bnw bF bS bout
  have hS := M.on.held.full
  obtain ⟨b0', b1'⟩ := PutKit.base_rs (k := k) (B := hd) (rest := [(63, 16)]) rfl (g := gE X)
    (d := m)
  have b0 : (hd.envAt k (gE X) m).base 0 = c.R - 8#64 := b0'.trans hg0.base
  have b1 : (hd.envAt k (gE X) m).base 1 = c.sa := b1'.trans hg0.sa
  have o0 : gE X 40 = BitVec.ofNat 64 sj.seg.own.1.1 := hg0.own0
  have o1 : gE X 41 = BitVec.ofNat 64 sj.seg.own.1.2 := hg0.own1
  have o2 : gE X 42 = BitVec.ofNat 64 sj.seg.own.2.1 := hg0.own2
  have o3 : gE X 43 = BitVec.ofNat 64 sj.seg.own.2.2 := hg0.own3
  have e45 : gE X 45 = c.pgt := hg0.pgt
  have e46 : gE X 46 = BitVec.ofNat 64 c.n := hg0.n
  have b2 : (hd.envAt k (gE X) m).base 2 = cp := by
    rw [← e63]
    exact Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := hd) (rest := [(63, 16)]) rfl hg0]; rfl)
  have hA0 := at_startR (k := k) (fr := fr) HF hex (B := hd) (j := 63) (n := 16) rfl rfl rfl rfl
    rfl (fun q hq ↦ by
      simp only [hd, List.mem_singleton] at hq
      subst hq
      show (gE X 61).toNat < 4
      rw [e61, toNat_small (by omega)]
      omega)
    M.df (by rw [e63]; exact bm) (by rw [e63]; exact bnw) (by rw [e63]; exact bF)
    (by rw [e63]; exact bS) (by rw [e63]; exact bout)
    (fun p hp ↦ by
      simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show rspOf m = (hd.envAt k (gE X) m).base 0 + BitVec.ofInt 64 8
        rw [b0, M.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show reg m .rbx = gE X 60
        rw [e60]; exact hrbx
      · show reg m .r14 = gE X 61
        rw [e61]; exact hr14
      · show reg m .rbp = gE X 62
        rw [e62]; exact hrbp
      · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm)
    (fun w hw ↦ by
      simp only [hd, segWords, segW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show WordAt m.dmem ((hd.envAt k (gE X) m).base 0 + BitVec.ofNat 64 8) 8
          ((hd.envAt k (gE X) m).base 1 + BitVec.ofInt 64 0).toNat
        rw [b0, b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _]
        exact M.segW
      · show WordAt m.dmem ((hd.envAt k (gE X) m).base 0 + BitVec.ofNat 64 104) 8
          ((hd.envAt k (gE X) m).base 2 + BitVec.ofInt 64 0).toNat
        rw [b0, b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
          FrameAddress.sub8_add _ 104 (by decide)]
        exact W.hdrs.cellsP
      · show WordAt m.dmem ((hd.envAt k (gE X) m).base 1 + BitVec.ofNat 64 224) 4 (gE X 40).toNat
        rw [b1, o0, toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)]
        exact hS.seg.own.1
      · show WordAt m.dmem ((hd.envAt k (gE X) m).base 1 + BitVec.ofNat 64 228) 4 (gE X 41).toNat
        rw [b1, o1, toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)]
        exact hS.seg.own.2.1
      · show WordAt m.dmem ((hd.envAt k (gE X) m).base 1 + BitVec.ofNat 64 232) 4 (gE X 42).toNat
        rw [b1, o2, toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)]
        exact hS.seg.own.2.2.1
      · show WordAt m.dmem ((hd.envAt k (gE X) m).base 1 + BitVec.ofNat 64 236) 4 (gE X 43).toNat
        rw [b1, o3, toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)]
        exact hS.seg.own.2.2.2
      · show WordAt m.dmem ((hd.envAt k (gE X) m).base 1 + BitVec.ofNat 64 72) 8 (gE X 45).toNat
        rw [b1, e45]
        exact hS.pages.1
      · show WordAt m.dmem ((hd.envAt k (gE X) m).base 1 + BitVec.ofNat 64 80) 8 (gE X 46).toNat
        rw [b1, e46, toNat_ofNat_of_wordAt hS.pages.2 le_rfl]
        exact hS.pages.2)
  -- The cell into R13, then the own test.
  obtain ⟨hw, hok, hcov⟩ := ok_hd
  have hU : Under ρ k X.d := M.under hp hR (hrm.looks (by rw [List.length_take]; omega))
  refine hU.walk hA0 (PutKit.cut_one hU.ok hU.hin rfl hg0 (by rw [e63]; exact M.has_temp hU cp_mem)) hw ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  have hcell : cellJ.eval (hd.envAt k (gE X) m) = BitVec.ofNat 64 (base + j) := by
    have hmul : ((Sym.bin .mul .W64 (.var 61) (.lit 4)).eval (hd.envAt k (gE X) m)).toNat =
        4 * j := by
      show (BinOp.apply .mul .W64 (gE X 61) (BitVec.ofNat 64 4)).toNat = _
      rw [e61]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_mul, Nat.mul_comm, toNat_small (by omega)]
    show (hd.envAt k (gE X) m).load 2 (0 + _) 4 = _
    rw [hmul, Nat.zero_add]
    exact Arith.Put.load_word b2 (W.cells j (by omega))
  have hg' : Gh X (gOf [(33, cellJ)] (hd.envAt k (gE X) m)) := by
    refine PutKit.Gh.of_eq hg0 (fun i _ ↦ ?_) hex
    by_cases hi : i = 33
    · subst hi
      show cellJ.eval _ = gE X 33
      exact hcell.trans hg0.t.symm
    · have hi' : (i == 33) = false := by simpa using hi
      show (sv [(33, cellJ)] i).eval _ = gE X i
      simp only [sv, List.lookup, hi', Option.getD_none]
      rfl
  have hA1 := PutKit.frame_leaf L (A := hd) (B := own1) (restA := [(63, 16)]) rfl rfl hA0
    (P' := PF X fr sj fun _ ↦ True) id rfl hok rfl (fun q hq ↦ by cases hq) hg' hl.1 hl.2.2
    (fresh2_none (by decide)) (fun q hq ↦ by simp [own1, mkCut] at hq)
    (Shape.bd L (⟨rfl, rfl, rfl⟩ : Shape own1 [] os) hg') id
  have hpg : X.d.s.own X.t = true → X.t / 65536 < X.d.n := fun ho ↦ by
    have ho' : (ProverAsm.Model.Segments.inRange sj.seg.own.1 X.t ||
        ProverAsm.Model.Segments.inRange sj.seg.own.2 X.t) = true := ho
    rw [M.own] at ho'
    have h : X.t < pageCells * c.n := sd.ownPaged X.t ho'
    have h' : X.t < 65536 * X.d.n := h
    exact Nat.div_lt_of_lt_mul h'
  refine (obs_done hU hO hG L hpg hA1).monoR fun st h ↦ ?_
  rcases h with ⟨g, hB⟩ | h
  · exact .inl (obs_out hj M W L hB)
  · exact .inr h

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
