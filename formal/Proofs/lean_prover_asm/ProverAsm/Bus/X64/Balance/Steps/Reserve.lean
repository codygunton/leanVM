module

public import ProverAsm.Bus.X64.Balance.Steps.Slot
public import ProverAsm.Bus.X64.Balance.Steps.Alloc
public import ProverAsm.Bus.X64.Balance.Build.Values
public import Bridge.ProverAsm.Statement.RawVec
import Elf.X64.Sym.Cfg.RtPost

/-!
# `prove_balance`'s shapes: the buffer grown

The shapes' buffer full (1620), the code calls `do_reserve_and_handle(&vec.buf, len, 1)` (`lean_vm_core`'s copy, the
pairs' alignment `8` and size `16` in RCX and R8) on the `Vec` at `272(%rsp)` (`ReserveSpecFor`); after it (1621)
the `Vec`'s capacity and buffer are the call's memory results (ghosts 1034, 1035) and the buffer, regrown or moved,
replaces the old one as the newest of the blocks (`StateB.regrow`).

The call's gift is the `RawVecInner` in the frame, within the call's ranges `clim` of region 0, and the old buffer,
which no region of `c1620` covers (`rt_call_eff_mix`, from `CallEff.of_rt_give`).

`grown_stepB` is the step of any call that grows a full `Vec` whose `RawVecInner` is in the frame
(`do_reserve_and_handle` here and at 1867, `grow_one` at 2069), of capacity 0 (its buffer dangling, no
block) or with a block; `reserve_stepB` is its form for `do_reserve_and_handle`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier (VecHdr Disjoint NotOwned BlocksLive Moved stackRegion)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

open ProverAsm.Model.Bus.Leaves (LeafBlock)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-- The pairs moved: the bytes of `ys`'s pairs at `b` now at `b'`. -/
theorem PairsAt.move {d d' : DataMem} {b b' : BitVec 64} {ys : List (Nat × Nat)} (h : PairsAt d b ys)
    (hby : BytesAt d' b' (NativeRustcX64.bytesOf d b (16 * ys.length))) (hnw : NoWrap b' (16 * ys.length)) :
    PairsAt d' b' ys := by
  refine ⟨hnw, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 j hj
  exact ⟨UsizeAt.of_bytesOf hby (by omega) h1, UsizeAt.of_bytesOf hby (by omega) h2⟩

/-! ## The growth's contracts in the shape of decision 14 (c)

`do_reserve_and_handle` and `grow_one` reach `raw_vec::handle_error` on two arms: `AllocError` (the allocation failed,
an environmental failure) and `CapacityOverflow` (the new capacity's bytes overflow `isize`, an internal panic).
Decision 14 (c) (`docs/ai/prover-fv/drafts/decision14c-atenvstop.diff`) rules out the second by a bound in the
callee's precondition (`ReserveFits`, `GrowOneFits`) that each grow site supplies, and lets the run stop only in a
set `Stp` (`SpecOrStopIn`, `SpecOrEnv`). Until that trusted change lands, part B states the callee's contract in that
shape here (`SpecOrStopInB`, `ReserveFitsB`, `GrowOneFitsB`, copies of the diff's definitions), and every grow site
proves the diff's bound. The swap is mechanical: `SpecOrStopInB` becomes `SpecOrStopIn`, `ReserveFitsB` and
`GrowOneFitsB` the trusted `ReserveFits` and `GrowOneFits`, and the sites take the new contracts in place of
`SpecOrStop.inB`. -/

/-- The diff's `SpecOrStopIn`: from `entry`, in a state with `P`, the machine returns as in `Q` or reaches `Stp`. -/
def SpecOrStopInB [Host] (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

/-- The diff's `minNonZeroCap`: the least capacity a `RawVec` of elements of `size` bytes grows to. -/
def minNonZeroCapB (size : Nat) : Nat := if size = 1 then 8 else if size ≤ 1024 then 4 else 1

/-- The diff's `ReserveFits`: `len + additional` (RSI, RDX) does not overflow, and the capacity `grow_amortized`
computes, in bytes, plus the alignment's slack, is at most `isize::MAX`. -/
def ReserveFitsB (size align : Nat) (h : VecHdr) (m : MachineData) : Prop :=
  (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 64 ∧
    size * max (max (2 * h.cap.toNat) ((reg m .rsi).toNat + (reg m .rdx).toNat)) (minNonZeroCapB size) + align ≤
      2 ^ 63

/-- The diff's `GrowOneFits`: the new capacity (twice the old, at least `4`) in bytes, plus the alignment's slack,
is at most `isize::MAX`. -/
def GrowOneFitsB (size align : Nat) (h : VecHdr) : Prop := size * max (2 * h.cap.toNat) 4 + align ≤ 2 ^ 63

/-- Today's contracts (`SpecOrStop`) in the diff's shape: any stop is in `AtStop`, and a bound `F` added to the
precondition. The swap point of decision 14 (c): once the diff lands, a site takes the trusted contract instead. -/
theorem SpecOrStop.inB [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : SpecOrStop entry P Q) (F : MachineData → Prop) : SpecOrStopInB AtStop entry (fun m ↦ P m ∧ F m) Q :=
  fun m hm ↦ h m hm.1

/-- **`do_reserve_and_handle(&vec.buf, len, 1)` on a full `Vec` fits** (`ReserveFitsB`, no `CapacityOverflow`):
elements of `2` to `1024` bytes, aligned to `8`, the capacity `len`, when `sz (2 len + 4) + 8 ≤ 2^63`. -/
theorem reserveFitsB_of {sz len : Nat} {hd : VecHdr} {m : MachineData} (hc : hd.cap.toNat = len)
    (hsi : reg m .rsi = BitVec.ofNat 64 len) (hdx : reg m .rdx = BitVec.ofNat 64 1) (hsz : 1 < sz)
    (hsz' : sz ≤ 1024) (hb : sz * (2 * len + 4) + 8 ≤ 2 ^ 63) : ReserveFitsB sz 8 hd m := by
  have hl : len < 2 ^ 63 := by
    have := Nat.le_mul_of_pos_left (2 * len + 4) (by omega : 0 < sz)
    omega
  have hmin : minNonZeroCapB sz = 4 := by
    unfold minNonZeroCapB
    split <;> omega
  unfold ReserveFitsB
  rw [hsi, hdx, hmin, hc, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  refine ⟨by omega, le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left sz ?_) 8) hb⟩
  omega

/-- **`grow_one` on a `Vec` of capacity `len` fits** (`GrowOneFitsB`, no `CapacityOverflow`), when
`sz (2 len + 4) + align ≤ 2^63`. -/
theorem growOneFitsB_of {sz align len : Nat} {hd : VecHdr} (hc : hd.cap.toNat = len)
    (hb : sz * (2 * len + 4) + align ≤ 2 ^ 63) : GrowOneFitsB sz align hd := by
  unfold GrowOneFitsB
  rw [hc]
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left sz (by omega)) align) hb

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {σ : RtState}

omit [Kraken.Labels] in
/-- A member of a list that is none of `blk`'s stays in it with `blk`'s members erased. -/
theorem mem_foldl_erase {x : BitVec 64 × Nat} :
    ∀ (blk l : List (BitVec 64 × Nat)), x ∈ l → (∀ y ∈ blk, y ≠ x) → x ∈ blk.foldl List.erase l
  | [], _, hx, _ => hx
  | y :: ys, _, hx, hne => mem_foldl_erase ys _ ((List.mem_erase_of_ne (hne y List.mem_cons_self).symm).mpr hx)
      fun z hz => hne z (List.mem_cons_of_mem _ hz)

omit [Kraken.Labels] in
/-- What is left after blocks are taken from a list was in it. -/
theorem mem_of_foldl_erase {x : BitVec 64 × Nat} :
    ∀ (blk l : List (BitVec 64 × Nat)), x ∈ blk.foldl List.erase l → x ∈ l
  | [], _, hx => hx
  | _ :: ys, _, hx => List.mem_of_mem_erase (mem_of_foldl_erase ys _ hx)

/-- **The state's facts across a call that regrows the newest blocks** `blk` (none or one, a `Vec`'s) of the
blocks into `(b', n')`, entered at the frame's base with `Sr` bytes of stack: the call's gift on the entry's stack or
in the old blocks, the runtime owning none of the gift but the old blocks; the new block the runtime's, not data
memory or the old blocks' before the call, and in place of the old among the live blocks. The older blocks' bytes
kept. -/
theorem StateB.regrow (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {blk L0 : List (BitVec 64 × Nat)}
    (hs : StateB rt σ0 m0 a σ (blk ++ L0) d1) {σ' : RtState} {G Gr : BitVec 64 → Prop}
    (hpost : RtPostGive rt Sr σ σ' G Gr d1 d2) (hGr : ∀ p, Gr p → InRegions blk p)
    (hG : ∀ p, G p → scratchRet m0 S p ∨ InRegions blk p)
    (hGo : ∀ p, G p → σ'.own p → InRegions blk p) {b' : BitVec 64} {n' : Nat} (hn' : 0 < n')
    (hlive : σ'.live = (b', n') :: blk.foldl List.erase σ.live)
    (hnew : ∀ i < n', σ.own (b' + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (b' + BitVec.ofNat 64 i)).isNone ∨
      InRegions blk (b' + BitVec.ofNat 64 i)) :
    StateB rt σ0 m0 a σ' ((b', n') :: L0) d2 ∧ ∀ q, InBlk L0 q → d2.dmem.get? q = d1.dmem.get? q := by
  obtain ⟨hrt, hk0, hB, hin, hls⟩ := hs
  have hfr := hpost.2.2.2.1
  have hk := hpost.keepGive
  obtain ⟨-, hpL0, hap⟩ := List.pairwise_append.mp hB.1
  have hsrc : ∀ p, InRegions blk p → σ0.own p ∨ Unm m0 p := fun p ⟨x, hx, hp⟩ => by
    obtain ⟨-, ⟨-, hnwO, hsrcO⟩, -⟩ := hB.2 x (List.mem_append_left _ hx)
    rw [inRange_iff hnwO] at hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
    exact (hsrcO i hi).1
  have hstk : ∀ p, scratchRet m0 S p → ¬(σ0.own p ∨ Unm m0 p) := fun p hp =>
    not_src (stack_entry h hp).1 (stack_entry h hp).2
  have hblk : ∀ q, InBlk L0 q → d2.dmem.get? q = d1.dmem.get? q := fun q hq => hfr q fun hc => by
    obtain ⟨hsq, hno, hmq⟩ := blk_byte hB (InBlk.of_append_right hq)
    rcases hc with hc | hc | hc | hc
    · exact hno hc
    · exact hstk q (scratch_byte h hSr hd hc).2 hsq
    · rcases hG q hc with hc | ⟨x, hx, hc⟩
      · exact hstk q hc hsq
      · obtain ⟨y, hy, h3, h4⟩ := hq
        have hxy := hap x hx y hy
        rw [inRange_iff (hB.2 x (List.mem_append_left _ hx)).2.1.2.1] at hc
        unfold Apart at hxy
        omega
    · rw [Option.isNone_iff_eq_none.mp hc] at hmq
      cases hmq
  have hown : ∀ q, σ'.own q → σ0.own q ∨ Unm m0 q := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h1 | h1 | h1
    · exact hrt.2.2 q h1
    · exact hk0.isNoneRt h1
    · exact hsrc q (hGo q h1 hq)
  have hla := hpost.2.2.1
  have hmemE : ∀ x ∈ L0, x ∈ blk.foldl List.erase σ.live := fun x hx =>
    mem_foldl_erase blk _ (hB.2 x (List.mem_append_right _ hx)).2.2 fun y hy he => by
      have hxy := hap y hy x hx
      have hx0 := (hB.2 x (List.mem_append_right _ hx)).1
      rw [he] at hxy
      unfold Apart at hxy
      omega
  have hmemL : ∀ x ∈ L0, x ∈ σ'.live := fun x hx => by
    rw [hlive]
    exact List.mem_cons_of_mem _ (hmemE x hx)
  have hnewL : (b', n') ∈ σ'.live := by
    rw [hlive]
    exact List.mem_cons_self
  obtain ⟨hmapN, hnwN, -⟩ := hla.2.2 _ hnewL
  refine ⟨⟨⟨hpost.2.1, ⟨hla, hpost.got, hpost.threads.1.trans hrt.2.1.2.2.1, hpost.threads.2.trans hrt.2.1.2.2.2⟩,
      hown⟩, hk0.trans_rt hk (fun _ h => h) (fun q hq => hq.elim (hrt.2.2 q) fun hq => hsrc q (hGr q hq)),
    ⟨List.Pairwise.cons (fun x hx => ?_) hpL0, fun x hx => ?_⟩, fun q hq => ?_, ?_⟩, hblk⟩
  · have hd' := hla.2.1
    unfold LiveDisjoint at hd'
    rw [hlive] at hd'
    exact (List.pairwise_cons.mp hd').1 x (hmemE x hx)
  · rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨hn', ⟨hmapN, hnwN, fun i hi => ⟨?_, hla.1 _ hnewL i hi⟩⟩, hnewL⟩
      rcases hnew i hi with h1 | h1 | h1
      · exact hrt.2.2 _ h1
      · exact hk0.isNoneRt h1
      · exact hsrc _ h1
    · obtain ⟨hxn, ⟨hmx, hnwx, hsx⟩, -⟩ := hB.2 x (List.mem_append_right _ hx)
      exact ⟨hxn, ⟨fun i hi => by rw [hblk _ (inBlk_of hx hnwx hi)]; exact hmx i hi, hnwx,
          fun i hi => ⟨(hsx i hi).1, hla.1 x (hmemL x hx) i hi⟩⟩,
        hmemL x hx⟩
  · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hin q hq)
    rcases hc with hc | hc | hc | hc
    · exact entry_not_own hrt hmq hnq hc
    · exact hsq (scratch_byte h hSr hd hc).2
    · rcases hG q hc with hc | hc
      · exact hsq hc
      · exact not_src hmq hnq (hsrc q hc)
    · have := hk0.getRt hnq hmq
      rw [Option.isNone_iff_eq_none.mp hc] at this
      cases this
  · refine hls.step (fun b hb hb1 => ?_) fun b hb => ?_
    · rw [hlive]
      exact List.mem_cons_of_mem _ (mem_foldl_erase blk _ hb1 fun y hy he =>
        Blocks.not_old (pre_rt h.toBalanceEntry) hB (List.mem_append_left _ hy) (he ▸ hb))
    · rw [hlive] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · refine .inr (forall_range hnwN fun i hi => ?_)
        rcases hnew i hi with h1 | h1 | h1
        · exact hrt.2.2 _ h1
        · exact hk0.isNoneRt h1
        · exact hsrc _ h1
      · exact .inl (mem_of_foldl_erase blk _ hb)

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- The call at 1620: `do_reserve_and_handle`, the `Vec`'s capacity and buffer its memory results. -/
def cb1620 : CallB :=
  { B := c1621, p := 7, res := [], resM := [(0, 280, 1034), (0, 288, 1035)], clim := [(0, 280, 296)],
    σ := some [(32, .var 36), (33, .var 38), (34, .var 39), (35, .var 40), (36, .var 41)],
    ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 35), (.rsi, .var 34), (.rdx, .var 33),
    (.rcx, .var 32), (.r8, .var 37)] }


omit [Host] in
/-- A `Vec`'s block of a positive capacity. -/
theorem block_pos {sz : Nat} {c p : BitVec 64} (hc : c ≠ 0) :
    ({ cap := c, ptr := p } : VecHdr).block sz = [(p, sz * c.toNat)] := by
  unfold VecHdr.block
  exact ite_eq_right hc

omit [Host] in
/-- A `Vec`'s block of a positive capacity `len`. -/
theorem block_ofNat {sz len : Nat} {p : BitVec 64} (hpos : 0 < len) (hlen : len < 2 ^ 64) :
    ({ cap := BitVec.ofNat 64 len, ptr := p } : VecHdr).block sz = [(p, sz * len)] := by
  have hc : BitVec.ofNat 64 len ≠ 0 := fun he => by
    have := congrArg BitVec.toNat he
    rw [toNat_ofNat_lt hlen] at this
    exact absurd this (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
  rw [block_pos hc, toNat_ofNat_lt hlen]

omit [Host] in
/-- The blocks past a `Vec`'s block, that block erased. -/
theorem VecHdr.block_foldl_erase (hd : VecHdr) (sz : Nat) (R : List (BitVec 64 × Nat)) :
    (hd.block sz).foldl List.erase (hd.block sz ++ R) = R := by
  unfold VecHdr.block
  split
  · rfl
  · exact List.erase_cons_head _ _

omit [Host] in
/-- A `Vec` grown to a capacity with `P` is grown to one with `P'` when `P` implies `P'`. -/
theorem GrownPost.mono [Kraken.Labels] {sz align S : Nat} {σ : RtState} {hd : VecHdr} {P P' : Nat → Prop} {keep : Nat}
    {m m' : MachineData} (hP : ∀ c, P c → P' c) (h : GrownPost sz align rt S σ hd P keep m m') :
    GrownPost sz align rt S σ hd P' keep m m' := by
  obtain ⟨σ', h', h1, h2, h3, h4⟩ := h
  exact ⟨σ', h', h1, h2, hP _ h3, h4⟩

/-- **A call that grows the full `Vec` whose `RawVecInner` is at `o(%rsp) + 8`** (`do_reserve_and_handle(&vec.buf,
len, 1)` or `grow_one(&vec.buf)`, at `lbl`), of elements of `sz` bytes: its capacity (ghost `gc`) and buffer (`gp`), its
block
(none for capacity 0, the buffer then dangling) the newest of the blocks; from `A` (the
frame's regions, then the entry's `XA` and ranges in other blocks, `hRx`) with
`BaseE XA A Q`, returning at `c.B` (the frame's regions only), the `Vec`'s capacity and buffer the call's memory
results.
The callee's precondition from the `Vec`'s and the call's facts (`hpre`); its postcondition the `Vec` grown, with room
for one more and every element kept (`hpost`). At `c.B` with `BaseB c.B Q'`, given, after the return, the runtime at
`σ'`, the `Vec`'s new buffer `h'` the newest of the blocks in place of the old, the older blocks' bytes kept, room for
one more, the old buffer's elements moved to the new and `Q'`; or a stop. The
leaf writes only the frame, not the `RawVecInner`. -/
theorem grown_stepE (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {sz align : Nat}
    {lbl : Label} {Pre : RtState → VecHdr → MachineData → Prop}
    {Post : RtState → VecHdr → MachineData → MachineData → Prop} {Stp : MachineState → Prop}
    {Fits : VecHdr → MachineData → Prop} {XA : List Nat}
    (hspec : ∀ σ hd, SpecOrStopInB Stp (Kraken.label! lbl) (fun m ↦ Pre σ hd m ∧ Fits hd m) (Post σ hd)) {A : Cut2}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) {o gc gp : Nat}
    (ho8 : 8 ≤ o) (ho : o + 16 ≤ fsz + 8)
    (hgcp : gc ≠ gp) (hwc : (⟨0, o, 8, .var gc⟩ : Write) ∈ A.words) (hwp : (⟨0, o + 8, 8, .var gp⟩ : Write) ∈ A.words)
    {c : CallB} {lf : Leaf}
    (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1)
    (hstop : lf.stop = .call lbl c.B.i) (hp7 : c.p = 7) (hcp : c.cp = []) (hres0 : c.res = [])
    (hresM : c.resM = [(0, o, gc), (0, o + 8, gp)]) (hclim : c.clim = [(0, o, o + 16)])
    (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true) (hfo : (limOf lf.S).all (·.1 == 0) = true)
    (hfree : ∀ t < 16, findWrite 0 (o + t) lf.S.mem = none)
    (hRx : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → Q σ L g st.data → ∀ r b n, 7 ≤ r → r ∉ XA →
      (A.regions g)[r]? = some (b, n) →
      ∃ x ∈ (VecHdr.block ⟨g gc, g gp⟩ sz).foldl List.erase L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2)
    (hrsB : c.B.rs = rsF ++ [])
    (hbdB : ∀ {env : Env}, env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) →
      ∀ q ∈ c.B.bounds, (q.1.eval env).toNat < q.2)
    (halB : c.B.aliases = [])
    (hQ : ∀ σ L, Q σ L g st.data → ∀ x ∈ VecHdr.block ⟨g gc, g gp⟩ sz, x ∈ L)
    (hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 o) (hfits : Fits ⟨g gc, g gp⟩ st1.data)
    (hpre : ∀ σ, st1.data.df = false → RtPre rt Sr σ st1.data →
      RawVecAt st1.data.dmem (reg st1.data .rdi) ⟨g gc, g gp⟩ → sz * (g gc).toNat < 2 ^ 63 →
      BlocksLive σ st1.data.dmem (VecHdr.block ⟨g gc, g gp⟩ sz) →
      Disjoint ((reg st1.data .rdi, 16) :: stackRegion st1.data Sr :: VecHdr.block ⟨g gc, g gp⟩ sz) →
      NotOwned σ [(reg st1.data .rdi, 16)] → GotApart (reg st1.data .rdi) 16 → Pre σ ⟨g gc, g gp⟩ st1.data)
    (hpost : ∀ σ d2, Post σ ⟨g gc, g gp⟩ st1.data d2 →
      GrownPost sz align rt Sr σ ⟨g gc, g gp⟩ ((g gc).toNat < ·) (g gc).toNat st1.data d2)
    (hB : ∀ (st2 : MachineState) σ σ' L (h' : VecHdr), StateB rt σ0 m0 a σ L st1.data → Q σ L g st.data →
      StateB rt σ0 m0 a σ' ((h'.ptr, sz * h'.cap.toNat) :: (VecHdr.block ⟨g gc, g gp⟩ sz).foldl List.erase L)
        st2.data →
      (∀ q, InBlk ((VecHdr.block ⟨g gc, g gp⟩ sz).foldl List.erase L) q →
        st2.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, InBlk L q → st1.data.dmem.get? q = st.data.dmem.get? q) → (g gc).toNat < h'.cap.toNat →
      sz * h'.cap.toNat < 2 ^ 63 →
      BytesAt st2.data.dmem h'.ptr (NativeRustcX64.bytesOf st1.data.dmem (g gp) (sz * (g gc).toNat)) →
      Mapped st1.data.dmem (g gp) (sz * (g gc).toNat) → (∀ x ∈ L, NoWrap x.1 x.2) →
      NoWrap h'.ptr (sz * h'.cap.toNat) → h'.ptr.toNat % align = 0 →
      c.ghosts A lf.S (A.envAt k g st.data) st2.data gc = BitVec.ofNat 64 h'.cap.toNat →
      c.ghosts A lf.S (A.envAt k g st.data) st2.data gp = h'.ptr →
      Q' σ' ((h'.ptr, sz * h'.cap.toNat) :: (VecHdr.block ⟨g gc, g gp⟩ sz).foldl List.erase L)
        (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c.B
      (BaseB rt S σ0 m0 a c.B Q') g' st2 (rtRel σ0.own)) ∨ Stp st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨hlim, hlow, hex, hrsp⟩ := leafOk_call_low hok
  have hw := leafOk_call_within hok
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hA.p
  set L0 := (VecHdr.block ⟨g gc, g gp⟩ sz).foldl List.erase L with hL0
  have hperm : L.Perm (VecHdr.block ⟨g gc, g gp⟩ sz ++ L0) := by
    have hsub := hQ σ L hq
    rw [hL0]
    unfold VecHdr.block at hsub ⊢
    split
    · exact List.Perm.refl _
    · rename_i hc
      refine List.perm_cons_erase (hsub _ ?_)
      split
      · exact absurd ‹_› hc
      · exact List.mem_singleton_self _
  have hm := hl.1
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsF_eq]; rfl
  have hb0 := region0 hA h0 (d := st.data)
  have hs1 := StateB.leaf h hS hA hreg hs hm hw (limOkE_of hlim hlimA)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkB : ∀ q, InBlk L q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    leaf_keepB h hS hA hreg hs1.2.2.1 hm hw (limOkE_of hlim hlimA) hfo
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hs1.2.2.1.2 x hx).2.1.2.1
  -- the frame's base and the `Vec`'s slot
  set fb := rspOf m0 - BitVec.ofNat 64 fsz with hfb
  have h17 : g 17 = fb := base17 hA
  rw [h17] at hrdi
  have hfr : ∀ o, o < fsz + 72 → (fb + BitVec.ofNat 64 o).toNat = fb.toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by rw [hlf]; omega)
  -- the `Vec`'s block: none, or a live block of fewer than `2 ^ 63` bytes
  have hB1 : Blocks σ0 m0 σ st1.data (VecHdr.block ⟨g gc, g gp⟩ sz ++ L0) :=
    ⟨(hperm.pairwise_iff fun h => Or.symm h).mp hs1.2.2.1.1, fun x hx => hs1.2.2.1.2 x (hperm.mem_iff.mpr hx)⟩
  have hblkF : ∀ x ∈ VecHdr.block ⟨g gc, g gp⟩ sz, 0 < x.2 ∧ NewBlk σ0 m0 σ st1.data x.1 x.2 ∧ x ∈ σ.live :=
    fun x hx => hB1.2 x (List.mem_append_left _ hx)
  have h63 : sz * (g gc).toNat < 2 ^ 63 := by
    by_cases hc : g gc = 0
    · rw [hc, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero]
      exact Nat.two_pow_pos _
    · have hx := (hblkF (g gp, sz * (g gc).toNat) (by rw [block_pos hc]; exact List.mem_cons_self)).2.2
      exact (hs1.1.2.1.1.2.2 _ hx).2.2.2.1
  have hmapO : Mapped st1.data.dmem (g gp) (sz * (g gc).toNat) := by
    by_cases hc : g gc = 0
    · intro o ho
      rw [hc, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero] at ho
      exact absurd ho (Nat.not_lt_zero o)
    · exact (hblkF (g gp, sz * (g gc).toNat) (by rw [block_pos hc]; exact List.mem_cons_self)).2.1.1
  have hsrc : ∀ q, InRegions (VecHdr.block ⟨g gc, g gp⟩ sz) q → σ0.own q ∨ Unm m0 q := fun q ⟨x, hx, hq⟩ => by
    obtain ⟨-, ⟨-, hnwB, hsrcB⟩, -⟩ := hblkF x hx
    rw [inRange_iff hnwB] at hq
    obtain ⟨j, hj, rfl⟩ := addr_of_range hq.1 hq.2
    exact (hsrcB j hj).1
  have hcapU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 o) (g gc).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := o) (v := .var gc) hwc hb0 (by omega) (fun t ht => hfree t (by omega))
  have hptrU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 (o + 8)) (g gp).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := o + 8) (v := .var gp) hwp hb0 (by omega)
      (fun t ht => by rw [Nat.add_assoc]; exact hfree (8 + t) (by omega))
  have hframe : ∀ j < 16, (m0.dmem.get? (fb + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome ∧
      ¬σ0.own (fb + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨h1, h2, -⟩ := frame_entry h.toBalanceEntry hS (i := o + j) (by omega)
    exact ⟨h1, h2⟩
  have hinR : ∀ q, InRange (fb + BitVec.ofNat 64 o) 16 q →
      ∃ j < 16, q = fb + BitVec.ofNat 64 o + BitVec.ofNat 64 j :=
    fun q hq => by
      rw [inRange_iff (by rw [hfr o (by omega)]; omega)] at hq
      exact addr_of_range hq.1 hq.2
  have hstkU : ∀ j < Sr + 8, scratchRet m0 S (rspOf st1.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 j) := fun j hj =>
    (callee_stack h.toBalanceEntry hSr hrsp1 (by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]
      exact hj)).1
  have hdr : Pre σ ⟨g gc, g gp⟩ st1.data := by
    refine hpre σ (hm.df.trans hdf) (callee_rtPre h.toBalanceEntry hSr hrsp1 hs1.2.1 hs1.1) ?_ h63 (fun x hx => ?_) ?_
        ?_ ?_
    · rw [hrdi]
      refine ⟨wordAt_of_usizeAt hcapU, ?_⟩
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact wordAt_of_usizeAt hptrU
    · obtain ⟨-, ⟨hmapB, hnwB, -⟩, hliveB⟩ := hblkF x hx
      exact ⟨hliveB, hmapB, hnwB⟩
    · rw [hrdi]
      unfold stackRegion
      have hst := toNat_sub_ofNat (x := rspOf st1.data) (n := Sr) (by rw [hrsp1, hlf]; omega)
      rw [hrsp1] at hst ⊢
      refine ⟨fun r hr => ?_, List.Pairwise.cons (fun r hr => ?_)
        (List.Pairwise.cons (fun r hr => ?_) (List.pairwise_append.mp hB1.1).1)⟩
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · unfold NoWrap; rw [hfr o (by omega)]; omega
        · unfold NoWrap; dsimp only; rw [hst, hlf]; omega
        · exact (hblkF r hr).2.1.2.1
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · unfold Apart; dsimp only; rw [hfr o (by omega), hst, hlf]; omega
        · have hapF := blk_apart hB1 (List.mem_append_left _ hr) (by decide : 0 < 16) hframe
          unfold Apart at hapF ⊢; dsimp only at hapF ⊢; omega
      · have hapS := blk_apart hB1 (List.mem_append_left _ hr) (n := Sr + 8) (by omega) fun j hj => by
          have := hstkU j hj
          rw [hrsp1] at this
          exact stack_entry h this
        unfold Apart at hapS ⊢; dsimp only at hapS ⊢; omega
    · rintro x ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi] at hin
      obtain ⟨j, hj, rfl⟩ := hinR x hin
      exact entry_not_own hs1.1 (hframe j hj).1 (hframe j hj).2
    · intro l hl t ht hin
      rw [hrdi] at hin
      obtain ⟨j, hj, he⟩ := hinR _ hin
      refine (pre_rt h.toBalanceEntry).2.2.2.2.2 l hl t ht ?_
      rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_scr h hS (by omega)
  have he : callEntry (A.envAt k g st.data) lf.stop = some (Kraken.Labels.label! lbl) := by
    rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := Stp) hA hok hl he (hspec σ ⟨g gc, g gp⟩) ⟨hdr, hfits⟩
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InRegions (VecHdr.block ⟨g gc, g gp⟩ sz) q ∨
      (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := BaseB rt S σ0 m0 a c.B Q') (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, h⟩) id
  obtain ⟨σ', h', hpost', hraw, hroom, hcap', hal, hbl', hby, hlive, hmv, hno, -, -, hdf2⟩ := hpost σ st2.data hq2
  dsimp only at hroom hby
  rw [hrdi] at hraw hno hpost'
  have hcap'0 : h'.cap ≠ 0 := fun he => by
    rw [he, show (0 : BitVec 64).toNat = 0 from rfl] at hroom
    omega
  have hblk' : h'.block sz = [(h'.ptr, sz * h'.cap.toNat)] := block_pos hcap'0
  rw [hblk'] at hlive hmv hbl'
  have hnwN : NoWrap h'.ptr (sz * h'.cap.toNat) := (hbl' _ List.mem_cons_self).2.2
  -- the gift: the `RawVecInner` in the frame, or the old buffer
  have hcall := rt_call_eff_mix (B := c.B)
    (g' := c.ghosts A lf.S (A.envAt k g st.data) st2.data) (p := 7) h hSr hA h0 hrsp1 hk1 hs1.1 hpost'
    (Gx := InRegions (VecHdr.block ⟨g gc, g gp⟩ sz)) (clim := [(0, o, o + 16)])
    (fun q hq => hq.imp_left fun hq => by
      rw [inRange_iff (by rw [hfr o (by omega)]; omega), hfr o (by omega)] at hq
      exact ⟨(0, o, o + 16), List.mem_singleton_self _, fb, fsz + 72, hb0, hq.1, by dsimp only; omega⟩)
    hsrc (fun _ h => h)
    (fun r b n hr j hj hc => by
      rcases Nat.lt_or_ge r 7 with h7 | h7
      · have := old_byte h hS hreg (.inl h7) hr j hj
        exact not_src this.1 this.2 (hsrc _ hc)
      · by_cases hrX : r ∈ XA
        · have := old_byte h hS hreg (.inr hrX) hr j hj
          exact not_src this.1 this.2 (hsrc _ hc)
        · obtain ⟨x, hx, h1, h2⟩ := hRx σ L hs1 hq r b n h7 hrX hr
          obtain ⟨y, hy, hiy⟩ := hc
          have hxw := (hB1.2 x (List.mem_append_right _ hx)).2.1.2.1
          have hap := (List.pairwise_append.mp hB1.1).2.2 y hy x hx
          obtain ⟨he, hlt⟩ := sub_addr hxw h1 h2 hj
          rw [inRange_iff (hblkF y hy).2.1.2.1, he] at hiy
          unfold NoWrap at hxw
          unfold Apart at hap
          rw [toNat_add_ofNat _ _ (by omega)] at hiy
          omega)
    (fun r b n hr j hj => RegOk.bytes h hS hreg hs1.1 hs1.2.2.1 hr hj)
  -- the state's facts after the call
  have hn' : 0 < sz * h'.cap.toNat :=
    (hpost'.2.2.1.2.2 _ (by rw [hlive]; exact List.mem_append_left _ List.mem_cons_self)).2.2.2.2.1
  obtain ⟨hs2, hkeep⟩ := StateB.regrow (b' := h'.ptr) (n' := sz * h'.cap.toNat) h hSr hrsp1
    ⟨hs1.1, hs1.2.1, hB1, hs1.2.2.2⟩ hpost' (fun _ h => h)
    (fun q hq => hq.imp_left fun hq => by
      obtain ⟨j, hj, rfl⟩ := hinR q hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_scr h hS (by omega))
    (fun q hq ho => hq.resolve_left fun hq' => hno q ⟨_, List.mem_singleton_self _, hq'⟩ ho)
    hn' (by rw [hlive]; rfl)
    (fun j hj => by
      rcases hmv with he | hH
      · refine .inr (.inr ⟨(h'.ptr, sz * h'.cap.toNat), by rw [← he]; exact List.mem_cons_self, ?_⟩)
        dsimp only
        rw [inRange_iff hnwN, toNat_add_ofNat _ _ (by unfold NoWrap at hnwN; omega)]
        omega
      · exact ((hH _ List.mem_cons_self).2.2 j hj).1)
  -- the ghosts after the call
  set g' := c.ghosts A lf.S (A.envAt k g st.data) st2.data with hg'
  have hg : ∀ j < 31, g' j = g j := fun j hj => gC_low hlow hex _ _ hj
  have hfc : ([(0, o, gc), (0, o + 8, gp)] : List (Nat × Nat × Nat)).find? (fun q => q.2.2 == gc) =
      some (0, o, gc) := by
    simp
  have hfp : ([(0, o, gc), (0, o + 8, gp)] : List (Nat × Nat × Nat)).find? (fun q => q.2.2 == gp) =
      some (0, o + 8, gp) := by
    simp [hgcp]
  have gcv : g' gc = BitVec.ofNat 64 h'.cap.toNat := by
    show gC (sigmaOf A c.B lf.S (exOf c.res c.resM)) c.res c.resM _ _ gc = _
    rw [hres0, hresM]
    unfold gC
    rw [hfc]
    show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 o) = _
    rw [Env.base_eq hb0]
    exact word_of_usizeAt (usizeAt_of_wordAt hraw.1 h'.cap.isLt)
  have gpv : g' gp = h'.ptr := by
    show gC (sigmaOf A c.B lf.S (exOf c.res c.resM)) c.res c.resM _ _ gp = _
    rw [hres0, hresM]
    unfold gC
    rw [hfp]
    show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8)) = _
    rw [Env.base_eq hb0]
    have := hraw.2
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [word_of_usizeAt (usizeAt_of_wordAt this h'.ptr.isLt), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hregB : RegOk σ0 S m0 c.B entryB g' ((h'.ptr, sz * h'.cap.toNat) :: L0) :=
    regOkB_of h hA hrsA hlabA hg hrsB fun r b n h7 hb => (no_new (by rw [hrsB]; rfl) h7 hb).elim
  have h0B : (c.B.envAt k g' st2.data).regions[0]? = some (fb, fsz + 72) := by
    show (c.B.regions _)[0]? = _
    rw [Cut.regions_get, hrsB, List.append_nil, rsF_eq]
    simp only [List.getElem?_cons_zero, Option.map_some, hg 17 (by decide), h17]
  have hposC : c.B.rs.all (0 < ·.2) = true := by rw [hrsB]; decide
  refine ⟨by rw [hp7, hclim]; exact hcall, (fun q hq => by rw [hcp] at hq; cases hq),
    hp7 ▸ freshB h hS hregB hs2.2.2.1 (fun q hq => by simpa using List.all_eq_true.mp hposC q hq)
      (fun r h7 hr => absurd hr (by rw [hrsB]; show ¬r < 7; omega))
      (fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new (by rw [hrsB]; rfl) h7 hb).elim),
    (fun _ hq => by rw [halB] at hq; cases hq),
    hbdB h0B, hdf2,
    fun j hj => (hg _ (by omega)).trans (hargs j hj), σ', (h'.ptr, sz * h'.cap.toNat) :: L0, hs2, hregB,
    hB st2 σ σ' L h' hs1 hq hs2
      (fun q ⟨y, hy, h1, h2⟩ => (hkeep q ⟨y, hy, h1, h2⟩).trans
        (hkB q ⟨y, hperm.mem_iff.mpr (List.mem_append_right _ hy), h1, h2⟩)) hkB hroom hcap' hby
      hmapO hnwL hnwN hal gcv gpv⟩

/-- **`grown_stepE` from a cut with the frame's regions only**, its leaf writing only the return address. -/
theorem grown_stepB (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {sz align : Nat}
    {lbl : Label} {Pre : RtState → VecHdr → MachineData → Prop}
    {Post : RtState → VecHdr → MachineData → MachineData → Prop} {Stp : MachineState → Prop}
    {Fits : VecHdr → MachineData → Prop}
    (hspec : ∀ σ hd, SpecOrStopInB Stp (Kraken.label! lbl) (fun m ↦ Pre σ hd m ∧ Fits hd m) (Post σ hd)) {A : Cut2}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st (rtRel σ0.own))
    (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) {o gc gp : Nat} (ho8 : 8 ≤ o) (ho : o + 16 ≤ fsz + 8)
    (hgcp : gc ≠ gp) (hwc : (⟨0, o, 8, .var gc⟩ : Write) ∈ A.words) (hwp : (⟨0, o + 8, 8, .var gp⟩ : Write) ∈ A.words)
    {c : CallB} {lf : Leaf}
    (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1)
    (hstop : lf.stop = .call lbl c.B.i) (hp7 : c.p = 7) (hcp : c.cp = []) (hres0 : c.res = [])
    (hresM : c.resM = [(0, o, gc), (0, o + 8, gp)]) (hclim : c.clim = [(0, o, o + 16)])
    (hwsc : c.ws = some [⟨0, 0, 8, .retAddr⟩]) (hrsB : c.B.rs = rsF ++ []) (hbdB : c.B.bounds = alignF ++ [])
    (halB : c.B.aliases = [])
    (hQ : ∀ σ L, Q σ L g st.data → ∀ x ∈ VecHdr.block ⟨g gc, g gp⟩ sz, x ∈ L)
    (hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 o) (hfits : Fits ⟨g gc, g gp⟩ st1.data)
    (hpre : ∀ σ, st1.data.df = false → RtPre rt Sr σ st1.data →
      RawVecAt st1.data.dmem (reg st1.data .rdi) ⟨g gc, g gp⟩ → sz * (g gc).toNat < 2 ^ 63 →
      BlocksLive σ st1.data.dmem (VecHdr.block ⟨g gc, g gp⟩ sz) →
      Disjoint ((reg st1.data .rdi, 16) :: stackRegion st1.data Sr :: VecHdr.block ⟨g gc, g gp⟩ sz) →
      NotOwned σ [(reg st1.data .rdi, 16)] → GotApart (reg st1.data .rdi) 16 → Pre σ ⟨g gc, g gp⟩ st1.data)
    (hpost : ∀ σ d2, Post σ ⟨g gc, g gp⟩ st1.data d2 →
      GrownPost sz align rt Sr σ ⟨g gc, g gp⟩ ((g gc).toNat < ·) (g gc).toNat st1.data d2)
    (hB : ∀ (st2 : MachineState) σ σ' L (h' : VecHdr), Q σ L g st.data →
      StateB rt σ0 m0 a σ' ((h'.ptr, sz * h'.cap.toNat) :: (VecHdr.block ⟨g gc, g gp⟩ sz).foldl List.erase L)
        st2.data →
      (∀ q, InBlk ((VecHdr.block ⟨g gc, g gp⟩ sz).foldl List.erase L) q →
        st2.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, InBlk L q → st1.data.dmem.get? q = st.data.dmem.get? q) → (g gc).toNat < h'.cap.toNat →
      sz * h'.cap.toNat < 2 ^ 63 →
      BytesAt st2.data.dmem h'.ptr (NativeRustcX64.bytesOf st1.data.dmem (g gp) (sz * (g gc).toNat)) →
      Mapped st1.data.dmem (g gp) (sz * (g gc).toNat) → (∀ x ∈ L, NoWrap x.1 x.2) →
      NoWrap h'.ptr (sz * h'.cap.toNat) → h'.ptr.toNat % align = 0 →
      c.ghosts A lf.S (A.envAt k g st.data) st2.data gc = BitVec.ofNat 64 h'.cap.toNat →
      c.ghosts A lf.S (A.envAt k g st.data) st2.data gp = h'.ptr →
      Q' σ' ((h'.ptr, sz * h'.cap.toNat) :: (VecHdr.block ⟨g gc, g gp⟩ sz).foldl List.erase L)
        (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c.B
      (BaseB rt S σ0 m0 a c.B Q') g' st2 (rtRel σ0.own)) ∨ Stp st2) st1 :=
  grown_stepE (XA := []) h hSr hspec { hA with p := hA.p } hrsA hlabA ho8 ho hgcp hwc hwp hok hl hstop hp7 hcp hres0
    hresM hclim (List.all_eq_true.mpr fun _ _ => rfl)
    (by unfold limOf; rw [leafOk_call_ws hwsc hok]; rfl)
    (fun t _ => by
      rw [leafOk_call_ws hwsc hok]
      simp only [findWrite]
      split
      · rename_i hc
        omega
      · rfl)
    (fun _ _ _ _ _ _ _ h7 _ hb => (no_new (by rw [hrsA]; rfl) h7 hb).elim)
    hrsB (fun h0 q hq => alignF_ok h (by omega) h0 q (by rw [hbdB, List.append_nil] at hq; exact hq)) halB hQ hrdi hfits
    hpre hpost fun st2 σ σ' L h' _ => hB st2 σ σ' L h'

/-- **`do_reserve_and_handle(&vec.buf, len, 1)` on the `Vec` at `272(%rsp)`**, of elements of `sz` bytes aligned to
8, full (its capacity `len` (ghost 1034), its buffer (1035) the newest of the blocks `(g 1035, sz len) :: L0`), from
`A` (the frame's regions only) with `BaseB A Q`, returning at `c.B` (the frame's regions only), the `Vec`'s capacity and
buffer the call's memory results (`grown_stepB`): at `c.B` with `BaseB c.B Q'`, given, after the return, the runtime at
`σ'`, the `Vec`'s new buffer `h'` the newest of the blocks in place of the old, the older blocks' bytes kept, room for
one more, the old buffer's `sz len` bytes moved to the new and `Q'`; or a stop. -/
theorem reserve_stepB (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {sz : Nat}
    {Stp : MachineState → Prop}
    (hres : ∀ σ hd, SpecOrStopInB Stp (Kraken.label! coreReserveSym)
      (fun m ↦ ReservePreFor sz 8 true rt Sr σ hd m ∧ ReserveFitsB sz 8 hd m) (ReservePostFor sz 8 rt Sr σ hd))
    {A : Cut2}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st (rtRel σ0.own))
    (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) (hw280 : (⟨0, 280, 8, .var 1034⟩ : Write) ∈ A.words)
    (hw288 : (⟨0, 288, 8, .var 1035⟩ : Write) ∈ A.words) {c : CallB} {lf : Leaf}
    (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1)
    (hstop : lf.stop = .call coreReserveSym c.B.i) (hp7 : c.p = 7) (hcp : c.cp = []) (hres0 : c.res = [])
    (hresM : c.resM = [(0, 280, 1034), (0, 288, 1035)]) (hclim : c.clim = [(0, 280, 296)])
    (hwsc : c.ws = some [⟨0, 0, 8, .retAddr⟩]) (hrsB : c.B.rs = rsF ++ []) (hbdB : c.B.bounds = alignF ++ [])
    (halB : c.B.aliases = [])
    (hQ : ∀ σ L, Q σ L g st.data → ∃ len L0, L = (g 1035, sz * len) :: L0 ∧ g 1034 = BitVec.ofNat 64 len ∧
      0 < len ∧ sz * len < 2 ^ 63)
    (hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 280) (hrsi : reg st1.data .rsi = g 1034)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 1) (hrcx : reg st1.data .rcx = BitVec.ofNat 64 8)
    (hr8 : reg st1.data .r8 = BitVec.ofNat 64 sz) (hfits : ReserveFitsB sz 8 ⟨g 1034, g 1035⟩ st1.data)
    (hB : ∀ (st2 : MachineState) σ σ' L len L0 (h' : VecHdr), Q σ L g st.data → L = (g 1035, sz * len) :: L0 →
      g 1034 = BitVec.ofNat 64 len → StateB rt σ0 m0 a σ' ((h'.ptr, sz * h'.cap.toNat) :: L0) st2.data →
      (∀ q, InBlk L0 q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, InBlk L q → st1.data.dmem.get? q = st.data.dmem.get? q) → len < h'.cap.toNat →
      sz * h'.cap.toNat < 2 ^ 63 →
      BytesAt st2.data.dmem h'.ptr (NativeRustcX64.bytesOf st1.data.dmem (g 1035) (sz * len)) →
      NoWrap h'.ptr (sz * h'.cap.toNat) →
      c.ghosts A lf.S (A.envAt k g st.data) st2.data 1034 = BitVec.ofNat 64 h'.cap.toNat →
      c.ghosts A lf.S (A.envAt k g st.data) st2.data 1035 = h'.ptr →
      Q' σ' ((h'.ptr, sz * h'.cap.toNat) :: L0) (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c.B
      (BaseB rt S σ0 m0 a c.B Q') g' st2 (rtRel σ0.own)) ∨ Stp st2) st1 := by
  -- the `Vec`'s block, the one of capacity `len`
  obtain ⟨-, -, σ, L, hs, -, hq⟩ := hA.p
  obtain ⟨len, L0, hL, h1034, hpos, h63⟩ := hQ σ L hq
  have hsz0 : 0 < sz := Nat.pos_of_ne_zero fun h0 => by
    have := (hs.2.2.1.2 _ (by rw [hL]; exact List.mem_cons_self)).1
    dsimp only at this
    rw [h0, Nat.zero_mul] at this
    exact Nat.lt_irrefl 0 this
  have hblk : ∀ {len : Nat}, g 1034 = BitVec.ofNat 64 len → 0 < len → sz * len < 2 ^ 63 →
      VecHdr.block ⟨g 1034, g 1035⟩ sz = [(g 1035, sz * len)] ∧ (g 1034).toNat = len ∧ sz < 2 ^ 64 :=
    fun {len} h1034 hpos h63 => by
      have := Nat.le_mul_of_pos_right sz hpos
      have := Nat.le_mul_of_pos_left len hsz0
      have hl64 : len < 2 ^ 64 := by omega
      rw [h1034, toNat_ofNat_lt hl64]
      exact ⟨block_ofNat hpos hl64, rfl, by omega⟩
  have hsz := (hblk h1034 hpos h63).2.2
  refine grown_stepB (align := 8) (o := 280) (gc := 1034) (gp := 1035)
    (Pre := fun σ hd => ReservePreFor sz 8 true rt Sr σ hd)
    (Post := fun σ hd => ReservePostFor sz 8 rt Sr σ hd) (Fits := ReserveFitsB sz 8) h hSr hres hA hrsA hlabA
    (by decide) (by decide) (by decide)
    hw280 hw288 hok hl hstop hp7 hcp hres0 hresM hclim hwsc hrsB hbdB halB (fun σ L hq => ?_) hrdi hfits
    (fun σ hdf hrt hraw _ hbl hdis hno hgot => ⟨hdf, hrt, hraw, Nat.le_of_eq (congrArg BitVec.toNat hrsi), hbl,
      fun _ => ⟨by rw [hrcx]; rfl, by rw [hr8, toNat_ofNat_lt hsz]⟩, hdis, hno, hgot⟩)
    (fun σ d2 hq => ?_) fun st2 σ σ' L h' hq hs2 hkeep hkB hroom hcap' hby _ _ hnwN _ g1034 g1035 => ?_
  · obtain ⟨len, L0, hL, h1034, hpos, h63⟩ := hQ σ L hq
    rw [(hblk h1034 hpos h63).1, hL]
    exact List.forall_mem_singleton.mpr List.mem_cons_self
  · have hq' : ReservePostFor sz 8 rt Sr σ ⟨g 1034, g 1035⟩ st1.data d2 := hq
    unfold ReservePostFor at hq'
    rw [hrsi, hrdx] at hq'
    exact GrownPost.mono (fun c (hc : (g 1034).toNat + (BitVec.ofNat 64 1).toNat ≤ c) => by
      have : (BitVec.ofNat 64 1).toNat = 1 := rfl
      omega) hq'
  · obtain ⟨len, L0, hL, h1034, hpos, h63⟩ := hQ σ L hq
    obtain ⟨hb, hlen, -⟩ := hblk h1034 hpos h63
    have hrest : (VecHdr.block ⟨g 1034, g 1035⟩ sz).foldl List.erase L = L0 := by
      rw [hb, hL]
      exact List.erase_cons_head _ _
    rw [hrest] at hs2 hkeep ⊢
    rw [hlen] at hroom hby
    exact hB st2 σ σ' L len L0 h' hq hL h1034 hs2 hkeep hkB hroom hcap' hby hnwN g1034 g1035

/-- **`do_reserve_and_handle` at 1620**: after it, the room for block `i`'s pair (`c1621`), or a stop. -/
theorem e1620_1621 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hres : ReserveSpecFor coreReserveSym 16 8 true rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1620 (BaseB rt S σ0 m0 a c1620 (Q1620 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1620 (.callTo cb1620) lf = true) {st1 : MachineState}
    (hl : lf.Holds (c1620.envAt k g st.data) k st1) (hstop : lf.stop = .call coreReserveSym 1621) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1621
      (BaseB rt S σ0 m0 a c1621 (Q1621 bks i)) g' st2 (rtRel σ0.own)) ∨ AtStop st2) st1 := by
  have hσ := leafOk_call_sigma (c := cb1620) rfl hok
  obtain ⟨-, -, -, -, -, -, L0, p, ks, hV, hi, hk4, h1034, h31, h34, h32, h33, h37, h35, h36, h41, h38, h39, h40r,
    hbg⟩ := hA.p
  have hregs : ∀ r v, (r, v) ∈ cb1620.args → reg st1.data r = v.eval (c1620.envAt k g st.data) := fun r v hr =>
    hl.1.regs r _ (leafOk_call_arg hok hr)
  -- no `CapacityOverflow`: at most `201` blocks, so at most `201` pairs
  have hlen : (chunk (ks.take i)).length ≤ 201 :=
    (List.length_filter_le _ _).trans ((List.length_take_le' _ _).trans hbg.2.2.2.2)
  have hfits : ReserveFitsB 16 8 ⟨g 1034, g 1035⟩ st1.data :=
    reserveFitsB_of (len := (chunk (ks.take i)).length)
      (by show (g 1034).toNat = _; rw [h1034, toNat_ofNat_lt (by omega)])
      (by rw [hregs .rsi (.var 34) (by simp [cb1620])]; exact h34)
      (by rw [hregs .rdx (.var 33) (by simp [cb1620])]; exact h33) (by decide) (by decide) (by omega)
  refine reserve_stepB h hSr (fun σ hd => SpecOrStop.inB (hres σ hd) _) hA rfl rfl (by decide) (by decide) hok hl
      hstop rfl rfl
    rfl rfl rfl rfl rfl rfl rfl
    (fun σ L hq => ?_) (by rw [hregs .rdi (.var 35) (by simp [cb1620])]; exact h35)
    (by rw [hregs .rsi (.var 34) (by simp [cb1620])]; exact h34.trans h1034.symm)
    (by rw [hregs .rdx (.var 33) (by simp [cb1620])]; exact h33)
    (by rw [hregs .rcx (.var 32) (by simp [cb1620])]; exact h32)
    (by rw [hregs .r8 (.var 37) (by simp [cb1620])]; exact h37) hfits ?_
  · obtain ⟨L0, p, ks, ⟨hL, -, hpos0, -, h63, -⟩, -, -, h1034, -⟩ := hq
    exact ⟨_, L0, hL, h1034, hpos0, by omega⟩
  intro st2 σ σ' L len L1 h' hq hLe h1034' hs2 hkeep hkB hroom hcap' hby hnwN g1034 g1035
  obtain ⟨L0, p, ks, hV, hi, hk4, h1034, h31, h34, h32, h33, h37, h35, h36, h41, h38, h39, h40r, hbg⟩ := hq
  have hpr := (hV.keep hkB).2.2.2.2.2
  obtain ⟨hL, hblks, hpos0, -, h63, -⟩ := hV
  obtain ⟨h16, rfl⟩ : 16 * (chunk (ks.take i)).length = 16 * len ∧ L0 = L1 := by
    obtain ⟨h1, h2⟩ := List.cons.inj (hLe.symm.trans hL)
    exact ⟨(Prod.mk.inj h1).2.symm, h2.symm⟩
  have hlen : (chunk (ks.take i)).length = len := by omega
  subst hlen
  have gv : ∀ j, cb1620.ghosts c1620 lf.S (c1620.envAt k g st.data) st2.data j = gC [(32, .var 36), (33, .var 38),
      (34, .var 39), (35, .var 40), (36, .var 41)] [] [(0, 280, 1034), (0, 288, 1035)] (c1620.envAt k g st.data)
      st2.data j := fun j => by
    show gC (sigmaOf c1620 cb1620.B lf.S (exOf cb1620.res cb1620.resM)) cb1620.res cb1620.resM _ _ j = _
    rw [hσ]
    rfl
  exact ⟨L0, p, ks, h'.cap.toNat,
    ⟨by rw [g1035], ⟨(Scan.keep (i := 0) ⟨hblks.1, hblks.2.1, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      hkeep).1, hblks.2.1, hblks.2.2⟩, hpos0, by omega, hcap',
      by rw [g1035]; exact hpr.move hby (by unfold NoWrap at hnwN ⊢; omega)⟩,
    hi, hk4, by omega, g1034, by rw [gv]; exact h31, by rw [gv]; exact h36, by rw [gv]; exact h41,
    by rw [gv]; exact h38, by rw [gv]; exact h39, by rw [gv]; exact h40r,
    hbg.keep (by rw [gv]; rfl) (by rw [gv]; rfl) hkeep⟩

/-- **The buffer full** (`c1620`): after `do_reserve_and_handle`, the room for block `i`'s pair, or a stop. -/
theorem step_c1620 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hres : ReserveSpecFor coreReserveSym 16 8 true rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1620
      (BaseB rt S σ0 m0 a c1620 (Q1620 bks i)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1621
      (BaseB rt S σ0 m0 a c1621 (Q1621 bks i)) g st (rtRel σ0.own)) ∨ AtStop st) st := by
  have hw := w1620_ok
  rw [w1620] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1620 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1620_1621 h hSr hres hA h1 hl rfl, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
