module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Plan

/-!
# An opcode handler's row piece (x86-64): `bump(c)`'s entry

From the entry, `used = max(used, c + 1)` (`ensure`), then the own tests:

- `entry_page`: an own cell below the pages' count, to the page's cut;
- `entry_over`: any other cell, the call of `Segment::over(self, c)`, to the overlay cell's cut or
  a stop entry in `over`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open Bump

public section

variable [Host] {k : Nat} {r : RC} {c : Nat}

namespace RC

theorem BLoc.c_lt (B : r.BLoc c) : c < 2 ^ 32 := by
  have := B.lt
  rw [show ProverAsm.Model.Execute.maxCells = 268435456 from rfl] at this
  omega

theorem BPre.c_lt (B : r.BPre c) : c < 2 ^ 32 := B.toBLoc.c_lt

/-- **The page table's slice is not the callees' outer memory.** -/
theorem not_O_pgt (P : r.Loc) {p : BitVec 64} (hp : InRange r.c.pgt (8 * r.c.n) p) : ¬ r.O p := by
  have H := P.on.held
  have hx : (r.c.pgt, 8 * r.c.n) ∈ segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg r.h r.c.gh
      r.s.mem.g := by simp [segRegions]
  have hnw : NoWrap r.c.pgt (8 * r.c.n) := H.disj.1 _ hx
  have hap : ∀ y ∈ pageRegs r.c.pg r.c.n ++ r.h.blocks ++ r.c.gh.blocks r.s.mem.g,
      Apart r.c.pgt (8 * r.c.n) y.1 y.2 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp H.disj.2).2).2).1
  obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_toNat hnw).1 hp).1 ((inRange_toNat hnw).1 hp).2
  rintro (hO | hR)
  · refine FrameAddress.not_out P.hf hnw (fun j hj ho ↦ H.notOwned _ ⟨_, hx, inRange_off0 hj⟩ ho)
      (FrameAddress.below_of_window P.hf (P.on.stack _ hx)) (fun y hy ↦ hap y (by
        simp only [List.mem_append] at hy ⊢; tauto))
      (fun y hy ↦ by rw [List.mem_singleton.1 hy]; exact H.offTable _ hx) i hi hO
  · obtain ⟨b, hb, hin⟩ := hR
    exact not_inRange_of_apart' (P.rows.live b hb).2.2 hnw (P.off.seg b hb _ hx) hin
      (inRange_off0 hi)

/-- **A cell of a block of the tables at a cut** (`len` bytes at `o` of the block): `Fresh2` for
a cut's one new region holding it, born. -/
theorem fresh2_blockCell (P : r.Loc) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} {d : MachineData} (hS : r.Seg σc hc sc tbc d) {B : Cut2}
    {more : List (Nat × Nat)} {j len : Nat} (hlen : 0 < len)
    (hrs : B.rs = rs0 ++ more ++ [(j, len)]) (h2ro : 2 ∈ B.ro)
    (hborn : (3 + more.length) ∈ B.born) {g' : Nat → BitVec 64} (hg : r.Gh g')
    (hM : ∀ q ∈ more, Apart (g' j) len (g' q.1) q.2)
    {blk : Region} (hblk : blk ∈ hc.blocks) {o : Nat} (ho : o + len ≤ blk.2)
    (hj : g' j = blk.1 + BitVec.ofNat 64 o) :
    Fresh2 r.m d r.O B g' (3 + more.length) := by
  have H := hS.step.held
  have hF := (Seg.frameOk P hS).1
  have hmb := mem_segRegions (sa := r.c.sa) (ga := r.c.ga) (pgt := r.c.pgt) (n := r.c.n)
    (pg := r.c.pg) (gh := r.c.gh) (t := sc.mem.g) hblk
  have hnwB : NoWrap blk.1 blk.2 := H.disj.1 _ hmb
  have hin : ∀ i < len, InRange blk.1 blk.2 (g' j + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hj, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_off0 (by omega)
  refine fresh2_at hrs h2ro hg (fun i hi ↦ mapped_byte (H.live blk hblk).2.1 (hin i hi))
    (by rw [hj]; exact (nw_sub hnwB ho hlen).1)
    (by rw [hj]; exact apart_sub hnwB ho hlen (Hints.apart_symm (hF.seg blk hmb)))
    (by rw [hj]; exact apart_sub hnwB ho hlen (Hints.apart_symm
      ((List.pairwise_cons.1 H.disj.2).1 blk (by simp [hblk]))))
    (fun _ ↦ by rw [hj]; exact apart_sub hnwB ho hlen (apart_got hnwB (by
      have := H.pos blk hblk; omega) (H.got _ hmb) (got_facts P).2.1))
    hM (fun h ↦ absurd hborn h) fun _ i hi ↦ ?_
  rcases hS.blocks_out ⟨blk, hblk, hin i hi⟩ with h | h
  · exact .inl h
  · exact .inr (Option.isNone_iff_eq_none.1 h)

/-- **`ensure(c)` and a return slot**: memory changed only in the return slot at `R - 8` and in
`used`'s word, which holds the new `used`: the machine `ensure c`. -/
theorem held_used (P : r.Loc) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} {d d' : MachineData} (hS : r.Seg σc hc sc tbc d)
    (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem fun a ↦ InRange (r.c.R - 8#64) 8 a ∨
      InRange (r.c.sa + 248#64) 8 a)
    (hu : WordAt d'.dmem (r.c.sa + 248#64) 8 (max sc.seg.used (c + 1))) :
    SegHeld σc d'.dmem r.c.sa hc (sc.ensure c) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc := by
  have H := hS.step.held
  have hF := (Seg.frameOk P hS).1
  have hslot : ∀ a, InRange (r.c.R - 8#64) 8 a → InRange (frameReg r.c.R).1 (frameReg r.c.R).2 a :=
    fun a ha ↦ inRange_of_off hF.noWrap (o := 0) (k := 8)
      (by show 0 + 8 ≤ frameRegBytes; decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ha)
  obtain ⟨hk1, hk2⟩ := patch_kept (a := r.c.R - 8#64) (n := 8) hk
  have H1 := H.ensure hk1 (fun a _ ha ↦ by
      by_cases h : InRange (r.c.R - 8#64) 8 a
      · exact patch_in h
      · rw [patch_out h]; exact hw a fun h' ↦ h'.elim h ha)
    (hu.of_agree fun i hi ↦ patch_out fun h ↦
      foot_not_frame H hF (p := r.c.sa + 248#64 + BitVec.ofNat 64 i)
        (.inl ⟨_, List.mem_cons_self, inRange_of_off (H.disj.1 _ List.mem_cons_self)
          (o := 248) (k := 8) (by show 248 + 8 ≤ segBytes; decide) (inRange_off0 hi)⟩) (hslot _ h))
  refine H1.agree hk2 fun a ha ↦ ?_
  by_cases h : InRange (r.c.R - 8#64) 8 a
  · exact absurd (hslot _ h) (foot_not_frame H hF ha)
  · exact (patch_out h).symm

/-- `used`'s word after a leaf whose writes to the segment's `248` are `usedW`'s. -/
theorem used_word (B : r.BLoc c) {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    {hc : SegHdrs} {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d')
    (h1 : (A.envAt k g st.data).regions[1]? = some (r.c.sa, 272))
    (h30 : (A.envAt k g st.data).vars 30 = BitVec.ofNat 64 c)
    (hL : SegLoads (A.envAt k g st.data) hc r.s r.c.pgt r.c.n)
    (hw : ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i)) :
    WordAt d'.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (c + 1)) := by
  have hacl := B.c_lt
  exact Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 248) (n := 8) (by decide) (v := usedS)
    hw (usedS_eval h30 hL.used hL.lt.2.2.2.2.2.1 (by omega))
    (by have := hL.lt.2.2.2.2.2.1; simp only [Nat.max_def]; split <;> omega) (by decide)

/-- `used`'s word after a leaf from a cut of `qE c` whose writes to the segment's `248` are
`usedS`'s. -/
theorem used_word_at (B : r.BLoc c) {A : Cut2} (hrsA : A.rs = rs0 ++ []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k A (r.qE c) g st) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d')
    (hw : ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i)) :
    WordAt d'.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (c + 1)) := by
  obtain ⟨hg, -, h30g, σc, hc, tbc, hS, -⟩ := hA.p
  obtain ⟨-, h1, -, -, hvars⟩ := env_gh (k := k) hrsA hg (d := st.data)
  exact used_word B hm h1 ((hvars 30).trans h30g) (loads hrsA hg hS.step.held) hw

/-- **The entry to the page's cut** (`c` own, its page in range), `used`'s word after the leaf
`max used (c + 1)` (`ensure`'s, written by the leaf or already there). -/
theorem entry_page_u (B : r.BLoc c) {pidx : Sym} (hpi : PageIdx pidx) {A : Cut2}
    (hrsA : A.rs = rs0 ++ []) (hrspA : A.S.reg .rsp = some (.ptr 0 8))
    {D : List (Nat × Nat × Nat)} {ip : Nat} {regs : List (Reg64 × Sym)} {ws : List Write}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k A (r.qE c) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + ip))
    {σx : List (Nat × Sym)}
    (hgk : ghKeys.all (fun j ↦ (σPageOf pidx ++ σx).lookup j == none) = true)
    (h30x : (σPageOf pidx ++ σx).lookup 30 = none)
    (hok : EdgeChk (σPageOf pidx ++ σx) A (pageOf D ip regs ws pidx) 3 S [(1, 248, 256)] = true)
    (hu : WordAt st'.data.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (c + 1)))
    (hown : r.s.own c = true) (hpg : c / pageCells < r.c.n) :
    r.At k (pageOf D ip regs ws pidx) (r.qPage c)
      (gOf (σPageOf pidx ++ σx) (A.envAt k g st.data)) st' := by
  have P := B.pre
  simp only [EdgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
  obtain ⟨hg, -, h30g, σc, hc, tbc, hS, -⟩ := hA.p
  obtain ⟨h0, h1, -, -, hvars⟩ := env_gh (k := k) hrsA hg (d := st.data)
  have H := hS.step.held
  have L : SegLoads (A.envAt k g st.data) hc r.s r.c.pgt r.c.n := loads hrsA hg H
  have hacl := B.c_lt
  have h30 : (A.envAt k g st.data).vars 30 = BitVec.ofNat 64 c := (hvars 30).trans h30g
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  have hw' : SameOutside st.data.dmem st'.data.dmem (InRange (r.c.sa + 248#64) 8) :=
    hso.mono fun a ha ↦ inLim_one (j := 1) (lo := 248) (hi := 256) h1 hnwS (by decide) ha
  have hSeg : r.Seg σc hc (s1 r.s c) tbc st'.data :=
    leaf_seg (sc' := s1 r.s c) P hrsA hrspA hA hS hm hok (by decide)
      (fun a ⟨q, hq, _⟩ ↦ by simp at hq) rfl rfl (H.ensure hk (fun p _ hp ↦ hw' p hp) hu)
  -- The page's slot.
  have hslot : gOf (σPageOf pidx ++ σx) (A.envAt k g st.data) 21 =
      r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells)) := by
    show (slotOf pidx).eval _ = _
    have hp : (Sym.load 1 72 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 r.c.pgt.toNat := L.pgt
    simp only [slotOf, eval_mkAdd64, eval_mkBin]
    rw [hp, hpi _ c hacl h30, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact congrArg _ (mul8_ofNat _)
  set g' := gOf (σPageOf pidx ++ σx) (A.envAt k g st.data) with hg'
  have hg2 : r.Gh g' := gh_of (k := k) (A := A) (d := st.data) (σ := σPageOf pidx ++ σx) hgk hg
  have h30' : g' 30 = BitVec.ofNat 64 c :=
    (Arith.Reads.RC.gOf_keep (σ := σPageOf pidx ++ σx) (j := 30) h30x).trans h30
  have H' := hSeg.step.held
  have hx : (r.c.pgt, 8 * r.c.n) ∈ segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg r.h r.c.gh
      r.s.mem.g := by simp [segRegions]
  have hnwP : NoWrap r.c.pgt (8 * r.c.n) := P.on.held.disj.1 _ hx
  have hle : 8 * (c / pageCells) + 8 ≤ 8 * r.c.n := by omega
  have hin : ∀ i < 8, InRange r.c.pgt (8 * r.c.n)
      (r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells)) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_off0 (by omega)
  refine next (B := pageOf D ip regs ws pidx) (Q' := r.qPage c) hA hm hpc hok hcov hhi hgk
    ?_ ?_ (by rfl)
    ⟨h30', hown, hpg, ⟨σc, hc, tbc, hSeg, trivial⟩, hslot⟩
  · -- the page's slot, read-only, the page table's
    refine fresh2_at (more := []) (j := 21) (len := 8) (by rfl) (by show 2 ∈ [2, 3]; decide) hg2
      ?_ ?_
      ?_ ?_ (fun h ↦ absurd (by show 3 + 0 ∈ [2, 3]; decide) h) (fun q hq ↦ by cases hq) ?_
      (fun h ↦ absurd h (by show 3 + 0 ∉ ([] : List Nat); decide))
    · rw [hslot]; intro i hi
      have := H'.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (8 * (c / pageCells) + i) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hslot]; exact (nw_sub hnwP hle (by decide)).1
    · rw [hslot]; exact apart_sub hnwP hle (by decide) (Hints.apart_symm (P.fr.seg _ hx))
    · rw [hslot]
      exact apart_sub hnwP hle (by decide)
        (Hints.apart_symm ((List.pairwise_cons.mp P.on.held.disj.2).1 (r.c.pgt, 8 * r.c.n)
          (List.mem_cons_of_mem _ List.mem_cons_self)))
    · intro _ i hi; rw [hslot]; exact not_O_pgt P (hin i hi)
  · intro q hq
    simp only [pageOf, mkCut, List.mem_singleton] at hq
    subst hq
    have hreg := regions_gh (k := k) (B := pageOf D ip regs ws pidx) (more := [(21, 8)]) rfl hg2
      (d := st'.data)
    have L' : SegLoads ((pageOf D ip regs ws pidx).envAt k g' st'.data) hc (s1 r.s c) r.c.pgt
        r.c.n := loads (more := [(21, 8)]) rfl hg2 H'
    have hp' : (Sym.load 1 72 8).eval ((pageOf D ip regs ws pidx).envAt k g' st'.data) =
        BitVec.ofNat 64 r.c.pgt.toNat := L'.pgt
    have e : (slotOf pidx).eval ((pageOf D ip regs ws pidx).envAt k g' st'.data) =
        r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells)) := by
      simp only [slotOf, eval_mkAdd64, eval_mkBin]
      rw [hp', hpi ((pageOf D ip regs ws pidx).envAt k g' st'.data) c hacl h30',
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact congrArg _ (mul8_ofNat _)
    show (slotOf pidx).eval _ = ((pageOf D ip regs ws pidx).envAt k g' st'.data).base 3 +
      BitVec.ofInt 64 0
    rw [e, Env.base_eq (by rw [hreg]; rfl), ← hslot, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

/-- **The entry to the page's cut** (`c` own, its page in range): `ensure`'s `used`, written by
the leaf (`usedS`). -/
theorem entry_page (B : r.BLoc c) {pidx : Sym} (hpi : PageIdx pidx) {A : Cut2}
    (hrsA : A.rs = rs0 ++ []) (hrspA : A.S.reg .rsp = some (.ptr 0 8))
    {D : List (Nat × Nat × Nat)} {ip : Nat} {regs : List (Reg64 × Sym)} {ws : List Write}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k A (r.qE c) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + ip))
    (hok : EdgeChk (σPageOf pidx) A (pageOf D ip regs ws pidx) 3 S [(1, 248, 256)] = true)
    (hw : ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i))
    (hown : r.s.own c = true) (hpg : c / pageCells < r.c.n) :
    r.At k (pageOf D ip regs ws pidx) (r.qPage c)
      (gOf (σPageOf pidx) (A.envAt k g st.data)) st' := by
  have h := entry_page_u (σx := []) B hpi hrsA hrspA hA hm hpc (by rfl) (by rfl)
    (by rw [List.append_nil]; exact hok) (used_word_at B hrsA hA hm hw) hown hpg
  rwa [List.append_nil] at h

/-- **The entry's call of `Segment::over(self, c)`**, `c` not own, its `u32` argument ESI the low
32 bits of `x`: to the overlay cell's cut with the overlay cell in its bucket, or a stop entry in
`over`; `used`'s word after the leaf `max used (c + 1)`. -/
theorem entry_over_u {E : RunCfg} (hF : E.Full) (hI : HIn E r.ctx) (B : r.BLoc c) (hO : OverE E r.c.rt r.c.S) {A : Cut2}
    (hrsA : A.rs = rs0 ++ []) (hrspA : A.S.reg .rsp = some (.ptr 0 8))
    {D : List (Nat × Nat × Nat)} {io : Nat}
    {regs : List (Reg64 × Sym)} {ws : List Write} {ret : Nat}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : r.At k A (r.qE c) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel io))
    (hcall : callOk2 [] [(.rax, 23)] [] A (overOf D io regs ws ret) 3 S [(0, 0, 8), (1, 248, 256)]
      [(1, 0, 272)] [] = true)
    (hwl : writesWithin S [(0, 0, 8), (1, 248, 256)] = true)
    (hcov : (low (A.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)])).all
      (covered [] (exOf [(.rax, 23)] []) A (overOf D io regs ws ret)) = true)
    (hhb : highBorn A (A.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)]) = true)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0)) {x : Sym}
    (hrsi : S.reg .rsi = some x)
    (hx : NativeRustcX64.Sym.low .W32 (x.eval (A.envAt k g st.data)) = BitVec.ofNat 32 c)
    (hu : WordAt st1.data.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (c + 1)))
    (hown : r.s.own c = false) :
    Eventually E.tr (fun st2 ↦
      r.At k (overOf D io regs ws ret) (r.qOver c)
        (gC [] [(.rax, 23)] [] (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  have P := B.pre
  obtain ⟨hg, hdf, h30g, σc, hc, tbc, hS, -⟩ := hA.p
  set V := A.envAt k g st.data with hV
  obtain ⟨h0, h1, -, -, hvars⟩ := env_gh (k := k) hrsA hg (d := st.data)
  have H := hS.step.held
  have hacl := B.c_lt
  have h30 : V.vars 30 = BitVec.ofNat 64 c := (hvars 30).trans h30g
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  have hso := hm.sameOutside_within hA.wf hwl
  have hk := hm.kept_ro hA.wf
  -- `ensure(c)`: `used`'s word; the return slot is the frame's.
  have hH1 : SegHeld σc st1.data.dmem r.c.sa hc (s1 r.s c) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
      tbc :=
    held_used P hS hk (hso.mono fun a ha ↦ by
      obtain ⟨q, hq, hin⟩ := inLim_range ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [Env.base_eq h0] at hin
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hin
        exact .inl hin
      · rw [Env.base_eq h1] at hin
        exact .inr hin) hu
  have hrdi1 : reg st1.data .rdi = r.c.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show V.base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h1]
    exact BitVec.add_zero _
  have hu32 : u32Arg st1.data .rsi = c := by
    have e : reg st1.data .rsi = x.eval V := hm.regs .rsi _ hrsi
    have h2 := congrArg BitVec.toNat hx
    simp only [Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
    unfold u32Arg
    rw [e, BitVec.toNat_setWidth, h2, Nat.mod_eq_of_lt hacl]
  -- `over`'s contract at this call.
  have hspec : E.SpecStop (Kraken.label! overLabel)
      (fun m ↦ SegCallPre r.c.rt r.c.S σc r.c.sa hc (s1 r.s c) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
        tbc m ∧ reg m .rdi = r.c.sa ∧ u32Arg m .rsi = c ∧ rspOf m = r.c.R - 8#64)
      (fun m m' ↦ SegCallPost r.c.rt r.c.S σc r.c.sa hc (s1 r.s c) r.c.pg r.c.pgt r.c.ga r.c.n
        r.c.gh tbc (sO r.s c) (fun _ ↦ False) (fun h' m' ↦ ∃ i ≤ h'.x.over.mask,
          (h'.x.over.ctrl i).toNat < 0x80 ∧ h'.x.over.key i = c ∧
          reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧ CellAt m'.dmem (reg m' .rax) (x0 r.s c))
        m m') := by
    rintro m ⟨hpre, hrd, hrs', hr⟩
    have := hO σc hc (s1 r.s c) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc m
      (by beta_reduce; rw [hrd]; exact ⟨hpre, hI.segIn hr hS.own rfl hS.step.g hS.step.empty⟩)
    simp only [hrd, hrs'] at this
    exact this
  refine callSeg hF hI (sc1 := s1 r.s c) (sc' := sO r.s c) P hrsA hrspA hA hS hm hpc rfl hcall hrsp1
    (by decide) (fun a ⟨q, hq, _⟩ ↦ by simp at hq) rfl rfl hH1 rfl (fun _ h ↦ h) hspec
    (fun h hr ↦ ⟨h, hrdi1, hu32, hr⟩) (over_segOwn _ _) (fun a ha ↦ FrameAddress.inLim_of h1
      (by have := (inRange_toNat hnwS).1 ha; omega) (by have := (inRange_toNat hnwS).1 ha; omega))
    (fun j hj b n hb ↦ ?_) hcov hhb (by decide) rfl ?_
  · rw [regions_gh (k := k) hrsA hg] at hb
    simp only [List.map_nil] at hb
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  · intro st2 σ' h' tb' hS2 hret hdf2
    obtain ⟨i, hi, hfull, hkey, hrax, hcell⟩ := hret
    set g' := gC [] [(.rax, 23)] [] V st2.data with hg'
    have hg2 : r.Gh g' := gh_gC (by decide) hg
    have h23 : g' 23 = reg st2.data .rax := rfl
    have h30' : g' 30 = BitVec.ofNat 64 c := (gC_keep (by decide) (by decide)).trans h30
    obtain ⟨blk, hblk, o, ho, hb8⟩ := over_cell_in hS2.step.held hi hfull
    refine ⟨fresh2_blockCell (more := []) P hS2 (by decide) (by rfl) (by show 2 ∈ [2]; decide)
      (by show 3 + 0 ∈ [3]; decide) hg2
      (fun q hq ↦ by cases hq) hblk ho (h23.trans (hrax.trans hb8)), fun q hq ↦ by
        simp [overOf, mkCut] at hq, h30', hown, ⟨σ', h', tb', hS2, i, hi, hfull, hkey, ?_⟩, ?_⟩
    · rw [h23, hrax]
    · rw [h23]; exact hcell

/-- **The entry's call of `Segment::over(self, c)`**, `c` not own, its `u32` argument ESI the low
32 bits of `x`: to the overlay cell's cut with the overlay cell in its bucket, or a stop entry in
`over`. -/
theorem entry_over_of {E : RunCfg} (hF : E.Full) (hI : HIn E r.ctx) (B : r.BLoc c) (hO : OverE E r.c.rt r.c.S) {A : Cut2}
    (hrsA : A.rs = rs0 ++ []) (hrspA : A.S.reg .rsp = some (.ptr 0 8))
    {D : List (Nat × Nat × Nat)} {io : Nat}
    {regs : List (Reg64 × Sym)} {ws : List Write} {ret : Nat}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : r.At k A (r.qE c) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel io))
    (hcall : callOk2 [] [(.rax, 23)] [] A (overOf D io regs ws ret) 3 S [(0, 0, 8), (1, 248, 256)]
      [(1, 0, 272)] [] = true)
    (hwl : writesWithin S [(0, 0, 8), (1, 248, 256)] = true)
    (hcov : (low (A.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)])).all
      (covered [] (exOf [(.rax, 23)] []) A (overOf D io regs ws ret)) = true)
    (hhb : highBorn A (A.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)]) = true)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0)) {x : Sym}
    (hrsi : S.reg .rsi = some x)
    (hx : NativeRustcX64.Sym.low .W32 (x.eval (A.envAt k g st.data)) = BitVec.ofNat 32 c)
    (hw : ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i))
    (hown : r.s.own c = false) :
    Eventually E.tr (fun st2 ↦
      r.At k (overOf D io regs ws ret) (r.qOver c)
        (gC [] [(.rax, 23)] [] (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 :=
  entry_over_u hF hI B hO hrsA hrspA hA hm hpc hcall hwl hcov hhb hrsp1 hrdi hrsi hx
    (used_word_at B hrsA hA hm hw) hown

/-- **The entry's call of `Segment::over(self, c)`**, `c` not own, ESI ghost 30. -/
theorem entry_over {E : RunCfg} (hF : E.Full) (hI : HIn E r.ctx) (B : r.BLoc c) (hO : OverE E r.c.rt r.c.S) {A : Cut2}
    (hrsA : A.rs = rs0 ++ []) (hrspA : A.S.reg .rsp = some (.ptr 0 8))
    {D : List (Nat × Nat × Nat)} {io : Nat}
    {regs : List (Reg64 × Sym)} {ws : List Write} {ret : Nat}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : r.At k A (r.qE c) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel io))
    (hcall : callOk2 [] [(.rax, 23)] [] A (overOf D io regs ws ret) 3 S [(0, 0, 8), (1, 248, 256)]
      [(1, 0, 272)] [] = true)
    (hwl : writesWithin S [(0, 0, 8), (1, 248, 256)] = true)
    (hcov : (low (A.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)])).all
      (covered [] (exOf [(.rax, 23)] []) A (overOf D io regs ws ret)) = true)
    (hhb : highBorn A (A.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)]) = true)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    (hrsi : S.reg .rsi = some (.var 30))
    (hw : ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i))
    (hown : r.s.own c = false) :
    Eventually E.tr (fun st2 ↦
      r.At k (overOf D io regs ws ret) (r.qOver c)
        (gC [] [(.rax, 23)] [] (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨-, -, h30, -⟩ := hA.p
  refine entry_over_of hF hI B hO hrsA hrspA hA hm hpc hcall hwl hcov hhb hrsp1 hrdi hrsi ?_ hw hown
  show NativeRustcX64.Sym.low .W32 (g 30) = _
  rw [h30]
  exact Arith.Reads.low32_ofNat c

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
