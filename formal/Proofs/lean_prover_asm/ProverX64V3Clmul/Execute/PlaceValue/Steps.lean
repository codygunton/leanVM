module

public import ProverX64V3Clmul.Execute.PlaceValue.Facts
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `place_value` (x86-64): the steps past the entry

- `allocA_step`, `allocB_step`: after a `malloc`, an allocation failure on a null pointer, else on;
- `cpy_step`: `memcpy(block, prior, 16 n)`, its return at `bytesC` with the block holding `prior`'s
  bytes;
- `splice_at`, `bytes_step`: the value spliced into the copy at `2 c`, the fills, then the second
  `malloc`'s return at `allocB`;
- `copy_step`: the cells copied to the result's block and the result's words written (`tailC`).
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.KeccakPlaceValue (code)
open ProverX64V3Clmul.Execute.SegWalk (placedBytes LimbsAt)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

public section

/-- The `0` bytes of stack below RSP and the return address, from `S`. -/
theorem stackOk_zero {m : MachineData} {S : Nat} (h : StackOk m S) : StackOk m 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.zero_le _, h2, fun i hi => ?_⟩
  have := h3 (S + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]

variable [Host] {k : Nat} {c : Call}

/-! ## `handle_error`'s argument -/

/-- Each leaf of a walk that calls `handle_error` has the layout's alignment in RDI. -/
def alignLeaf (l : Leaf) : Bool :=
  match l.stop with
  | .call f _ => f != handleErrorLabel || match l.S.reg .rdi with | some (.lit v) => v != 0#64 | _ => false
  | _ => true

omit [Host] in
/-- **The two walks after `malloc` call `handle_error` with an alignment (`1`, then `8`).** -/
theorem alloc_stop : ∀ cc : Fin 8,
    ((run code (jumpTable code) cuts 24 (allocA cc.val).S).getD []).all alignLeaf = true ∧
      ((run code (jumpTable code) cuts 302 (allocB cc.val).S).getD []).all alignLeaf = true := by
  decide +kernel

omit [Host] in
/-- RDI at `handle_error`. -/
theorem stop_rdi [Host] {E : Env} {S : SState} {d : MachineData} {i j : Nat} {S0 : SState} {cs : List (SBool × Bool)} {ls : List Leaf}
    (hm : Match E S d) (h : ((run code (jumpTable code) cuts i S0).getD []).all alignLeaf = true)
    (hw : run code (jumpTable code) cuts i S0 = some (⟨cs, S, .call handleErrorLabel j⟩ :: ls)) : reg d .rdi ≠ 0 := by
  rw [hw] at h
  simp only [Option.getD_some, List.all_cons, alignLeaf, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h
  replace h := h.1
  split at h
  · rename_i v hv
    have e : reg d .rdi = v := hm.regs .rdi _ hv
    rw [e]
    exact bne_iff_ne.mp h
  · cases h

/-! ## After the first `malloc` -/

/-- **After the first `malloc`**: an allocation failure on a null pointer, else `memcpy`'s call. -/
theorem allocA_step (hE : c.E.Ok) (he : Entry c) (w : WalkSet c.cc.val) (hp : Placed code k)
    (hnext : ∀ g st, At2 k c.m0 fsz (Out c) noH (cpy c.cc.val) (Pc c) g st (rtRel c.σ.own) → Goal c st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) noH (allocA c.cc.val) (Pa c) g st (rtRel c.σ.own)) : Goal c st := by
  obtain ⟨-, -, -, -, hok, hcv, -⟩ := w.ok
  have hrs : (allocA c.cc.val).rs = baseRs ++ [] := rfl
  have hlab : (allocA c.cc.val).labels = baseLabels := rfl
  obtain ⟨-, -, -, -, -, -, h21, -⟩ := cut_ghosts hrs hlab hA
  have hP := hA.p
  have hin : (allocA c.cc.val).In (c.E.Rd st.data.dmem) (c.E.Wr st.data.dmem) g := by
    obtain ⟨σ0, h0⟩ := hP.rt
    exact h0.elim (fun h0 => cut_in hE he hrs hlab rfl hA h0.2.1 (fun _ h => nomatch h) (by simp [allocA, mk, dirtyAll]))
      fun h0 => cut_in hE he hrs hlab rfl hA h0.2 (fun _ h => nomatch h) (by simp [allocA, mk, dirtyAll])
  refine At2.walkE hE hp hA hin w.hA ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr (handle_alloc hE hpc (stop_rdi hm (alloc_stop c.cc).1 w.hA)
        (let ⟨_, h⟩ := hP.rt; (h.resolve_right fun h => h.1 ((cond_nz hc.1).mpr rfl)).2.2))), fun st' ⟨hm, hc, hpc⟩ => ?_,
      trivial⟩
  set E := (allocA c.cc.val).envAt k g st.data with hV
  have ha0 : g 30 ≠ 0 := fun h0 => absurd ((cond_nz hc.1).mp h0) (by decide)
  obtain ⟨σ', hrt⟩ := hP.rt
  have hrt0 : RtNow c σ' [(g 30, c.blk)] st.data := (hrt.resolve_left fun h => ha0 h.1).2
  have hrt1 := RtNow.leaf hA hrt0 hm (edgeOk2_within hok) (frame_writes he hrs hA hrt0)
  have hg : ∀ j, gOf [] E j = g j := fun j => gOf_keep rfl
  exact hnext _ _ (At2.next (B := cpy c.cc.val) hA hm hpc hok (fresh2_none (Nat.le_of_eq rfl))
    (fun q hq => by cases hq)
    (bounds_ok he (by rw [base6 (B := cpy c.cc.val) (more := []) rfl, hg, h21]))
    (covered_cov (fun _ _ => rfl) hcv fun _ h => h)
    ⟨hm.df.trans hP.df, by rw [hg]; exact ha0, σ', by rw [hg]; exact hrt1⟩)

/-! ## `memcpy` -/

/-- **`memcpy(block, prior, 16 n)`**: its return at `bytesC`, the block (region 12, born) holding
`prior`'s bytes. -/
theorem cpy_step (hE : c.E.Ok) (hbud : c.E.rt.budget ≤ c.S) (he : Entry c) (w : WalkSet c.cc.val) (hp : Placed code k)
    (hnext : ∀ g st, At2 k c.m0 fsz (Out c) noH (bytesC c.cc.val) (Py c) g st (rtRel c.σ.own) → Goal c st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) noH (cpy c.cc.val) (Pc c) g st (rtRel c.σ.own)) : Goal c st := by
  obtain ⟨-, -, -, -, -, -, hok, hcv, hrsp, hrdi, hrsi, hrdx, -⟩ := w.ok
  have hrs : (cpy c.cc.val).rs = baseRs ++ [] := rfl
  have hlab : (cpy c.cc.val).labels = baseLabels := rfl
  obtain ⟨-, -, -, -, -, -, h21, -⟩ := cut_ghosts hrs hlab hA
  have hP := hA.p
  obtain ⟨σ', hrt0⟩ := hP.rt
  have hq : (g 30, c.blk) ∈ [(g 30, c.blk)] := List.mem_singleton_self _
  have hn := nOf_le c.cc
  have hpl : 16 * c.prior.length = c.blk := by rw [he.len]
  have hblk0 : 0 < c.blk := by simp only [Call.blk, Call.n]; omega
  have hpr : Mapped c.m0.dmem c.pp c.blk ∧ NoWrap c.pp c.blk ∧ Clean c c.pp c.blk ∧
      Apart c.base (fsz + 8) c.pp c.blk := by
    have h := he.priorOk
    have hc := he.clean_read h
    have hf := he.read_frame h (by dsimp only; rw [hpl]; exact hblk0)
    dsimp only at hc hf
    rw [hpl] at h hc hf
    exact ⟨h.1, h.2.1, hc, hf⟩
  have hin := cut_in hE he hrs hlab rfl hA hrt0 (fun _ h => nomatch h) (by simp [cpy, mk, dirtyAll])
  refine At2.walkE hE hp hA hin w.hC ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := (cpy c.cc.val).envAt k g st.data with hV
  have hb : rspOf st1.data = c.base := by rw [rsp_of hrs hA hm hrsp]; exact BitVec.add_zero _
  have hk01 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1 : KeptOff c.σ.own c.m0.dmem st1.data.dmem := (hA.kept.trans hk01).off
  have hW := callOk2_within hok
  have hrt1 : RtNow c σ' [(g 30, c.blk)] st1.data :=
    RtNow.leaf hA hrt0 hm hW (frame_writes he hrs hA hrt0)
  have hpre1 := he.rtPre_call hrt1 hb hk1
  have hrdi' : reg st1.data .rdi = g 30 := hm.regs .rdi _ hrdi
  have hrsi' : reg st1.data .rsi = c.pp := (hm.regs .rsi _ hrsi).trans (hA.fixed.regs .rsi)
  have hrdx' : (reg st1.data .rdx).toNat = c.blk := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ hrdx]
    show (BitVec.ofNat 64 (16 * nOf c.cc.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hH := hrt1.handed _ hq
  have hheap := hrt1.heapish hq
  have hfr8 : Clean c c.base 8 := by
    have h := he.frame_clean.sub (o := 0) (n' := 8) (by simp [fsz]) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have hpre : MemcpyPre st1.data := by
    unfold MemcpyPre
    dsimp only
    rw [hrdi', hrsi', hrdx', hb]
    exact ⟨stackOk_zero hpre1.1, hH.1, hpr.2.2.1.mapped hk1, hH.2.1, hpr.2.1,
      apart_of_heapish hblk0 hblk0 hheap hpr.2.2.1, apart_of_heapish hblk0 (by decide) hheap hfr8⟩
  have hsW : SameOutside c.m0.dmem st1.data.dmem (CallW c.σ c.T c.m0 (InRange c.out SegWalk.placedBytes)) :=
    ((callW_frame he hrs hA hrt0 (fun _ h => nomatch h) (by simp [cpy, mk, dirtyAll])).trans (hm.sameOutside_within hA.wf hW)).mono fun a h =>
      h.elim id (callW_dirty he hrs hA hrt0 (fun _ h => nomatch h) (by simp [lim0, dirtyAll]))
  refine Eventually.bindR (At2.callR hA hm hpc (hE.memcpyFn hbud).spec
    ⟨⟨⟨hpre, hpre1.1, .of_rt (by call_rule hm.df.trans hP.df) hpre1 fun q hq' => by
          rw [hrdi', hrdx'] at hq'
          obtain ⟨i, hi, rfl⟩ := InRange.offset hq'
          exact hpre1.2.2.1.1 _ (by rw [hrt1.live]; exact List.mem_append_left _ hq) i hi⟩,
        fun q hq' => by
          rw [hrsi', hrdx'] at hq'
          exact he.pin.prior σ' _ hrt1.at'.1 hrt1.at'.2.1 (fun b hb => by rw [hrt1.live]; exact List.mem_append_right _ hb) q
            (by rwa [hpl]),
        fun q hq' => by
          rw [hrdi', hrdx'] at hq'
          exact (block_in hE he hrt1 hsW hq hq').2⟩,
      fun q hq' => he.pin.stk q (he.scratch_sub hb hq')⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 12) (lim := lim0) (clim := []) (cp := [])
    (H' := noH) (P' := Py c)
    (Rc := fun a => InRange (g 30) c.blk a ∨ scratch st1.data c.S a) hok
    fun st2 ⟨⟨⟨dd, ⟨_, hbytes, hsame, hsaved⟩, hsd⟩, hk12⟩, hdf2⟩ => ?_) fun st2 h => hnext _ _ h
  rw [hrdi', hrsi', hrdx'] at hbytes
  rw [hrdi', hrdx'] at hsame
  have hg : ∀ j, gC [] [] [] E st2.data j = g j := fun j => gC_keep rfl rfl
  have hso12 : SameOutside st1.data.dmem st2.data.dmem
      (fun a => InRange (g 30) c.blk a ∨ scratch st1.data c.S a) := hsame.trans hsd
  have hinb : ∀ {a}, InRange (g 30) c.blk a → Heapish c a := fun h => hrt1.heapish_in hq h
  -- the block holds `prior`'s bytes
  have hblk2 : ∀ i < c.blk, st2.data.dmem.get? (g 30 + BitVec.ofNat 64 i) =
      (priorBytes c.prior)[i]? := by
    intro i hi
    have hns : ¬scratch st1.data c.S (g 30 + BitVec.ofNat 64 i) := fun h =>
      he.not_scratchRet_of_heapish (hheap i hi) (he.scratch_sub hb (scratchRet_of_scratch h))
    have h1 : st1.data.dmem.get? (c.pp + BitVec.ofNat 64 i) = (priorBytes c.prior)[i]? :=
      (clean_kept he hrs rfl hA hm hW hpr.2.2.1 hpr.2.2.2 hi).trans
        (bytes_prior he.priorAt (by omega))
    have hlen : i < (priorBytes c.prior).length := by rw [priorBytes_length]; omega
    rw [hsd _ hns]
    show dd.get? _ = _
    rw [hbytes i (by simpa [NativeRustcX64.bytesOf] using hi)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, h1,
      List.getElem?_eq_getElem hlen, Option.getD_some]
  have hrt2 : RtNow c σ' [(g 30, c.blk)] st2.data :=
    hrt1.keep hso12 hk12
      (fun a h => h.elim (fun h => hrt1.safe_in hq h)
        fun h => he.safe_scratch hrt1.own hb (scratchRet_of_scratch h))
      (fun a h => h.elim (fun h => hH.1.isSome_of_inRange h)
        fun h => hpre1.1.isSome_of_scratch (Nat.le_refl _) h)
  refine ⟨⟨hso12.mono fun a h => .inr (.inl h), fun a h => ?_, fun r b n hr i hi h => ?_, Kept.toRel hk12,
      hsaved.1⟩, (fun c hc => by cases hc), ?_, (fun q hq => by cases hq),
    bounds_ok he (by rw [base6 (B := bytesC c.cc.val) (more := [(30, 16 * nOf c.cc.val)]) rfl,
      hg, h21]),
    fun a h => .inl (covered_all (gC_gok _ _ _ _ _) hcv (h.elim id False.elim)),
    ⟨hdf2, by rw [hg]; exact hP.a0, ⟨σ', by rw [hg]; exact hrt2⟩,
      fun i hi => by rw [hg]; exact hblk2 i hi⟩⟩
  · -- the callee's footprint: the block and the callee's stack
    rcases h with h | h
    · exact (hinb h).elim (fun h => .inl (.inl h)) .inr
    · exact .inl (he.scratch_out hb h)
  · -- the cut's regions are clean, apart from it
    have hr12 := lt12 hrs hr
    have hc := base_clean he hrs hlab hA hr12 hr
    rcases h with h | h
    · exact heapish_not_clean (hinb h) hc hi rfl
    · exact he.not_scratch_clean hb hc hi h
  · -- the block, born
    refine fresh2_new (p := 12) rfl (List.mem_singleton_self 12) (b := g 30) (n := c.blk) rfl
      (mapped_kept hk12 hH.1) hH.2.1 (fun r2 b2 n2 hne hr2 _ => ?_)
      (fun i hi => (hheap i hi).elim (fun h => .inl (.inl h))
        fun h => .inr (Option.isNone_iff_eq_none.mp h))
    have hr13 : r2 < 13 := by
      refine Classical.byContradiction fun h => ?_
      rw [Cut.regions_get, List.getElem?_eq_none (by
        rw [show (bytesC c.cc.val).rs.length = 13 from rfl]; omega)] at hr2
      simp at hr2
    have hr12 : r2 < 12 := by omega
    have hr2' : ((cpy c.cc.val).envAt k g st.data).regions[r2]? = some (b2, n2) := by
      change ((cpy c.cc.val).regions g)[r2]? = _
      rw [← regions_base_eq hrs (B' := bytesC c.cc.val) (more' := [(30, 16 * nOf c.cc.val)]) rfl
        hg hr12]
      exact hr2
    exact apart_of_heapish hblk0 (base_pos hrs hr12 hr2') hheap (base_clean he hrs hlab hA hr12 hr2')

/-! ## The splice and the fills -/

/-- **The copy after the splice**: the walk from `bytesC` leaves at `2 c` the lanes' first 20
bytes, and the rest of the copy is `prior`'s: the cells `spliced` holds. -/
theorem splice_at (he : Entry c) (w : WalkSet c.cc.val) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) noH (bytesC c.cc.val) (Py c) g st (rtRel c.σ.own)) {σ' : RtState}
    (hrt0 : RtNow c σ' [(g 30, c.blk)] st.data) {d' : MachineData}
    (hm : Match ((bytesC c.cc.val).envAt k g st.data) w.sY d') : Spl c (g 30) d' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hspl, -⟩ := w.ok
  have hrs : (bytesC c.cc.val).rs = baseRs ++ [(30, 16 * nOf c.cc.val)] := rfl
  have hlab : (bytesC c.cc.val).labels = baseLabels := rfl
  obtain ⟨-, -, h2, -⟩ := cut_ghosts hrs hlab hA
  have hP := hA.p
  have hn := nOf_le c.cc
  have hcl := c.cc.isLt
  have hk : keccakValueBytes = 20 := rfl
  set E := (bytesC c.cc.val).envAt k g st.data with hV
  have h12 : E.regions[12]? = some (g 30, c.blk) := rfl
  have hb2 : E.base 2 = c.lp := by
    rw [Env.base_eq (n := 24) (by rw [region_base hrs (by decide)]; rfl), h2]
  have hle : 2 * c.cc.val + keccakValueBytes ≤ 16 * c.prior.length := by
    rw [he.len, hk]; simp only [Call.n, nOf]; omega
  have hq : (g 30, c.blk) ∈ [(g 30, c.blk)] := List.mem_singleton_self _
  -- the lanes' first 24 bytes at `st`
  have hl := he.reads _ List.mem_cons_self
  have hlf : Apart c.base (fsz + 8) c.lp 24 := by
    have := he.read_frame hl.1 (by dsimp only; decide)
    dsimp only at this
    unfold Apart at this ⊢
    omega
  have hlo : Apart c.out placedBytes c.lp 24 := by
    have := hl.2
    dsimp only at this
    unfold Apart at this ⊢
    omega
  have hlane : ∀ l (hl : l < 25), Keccak.lane c.lanes l = c.lanes[l] := fun l hl => by
    simp [Keccak.lane, hl]
  have lanes_byte : ∀ j < 24, E.mem0.get? (c.lp + BitVec.ofNat 64 j) =
      some (Sym.byteOf (Keccak.lane c.lanes (j / 8)).toBitVec (j % 8)) := by
    intro j hj
    have hd : ∀ a, InLim E (bytesC c.cc.val).dirty a → InRange c.base (fsz + 8) a ∨
        InRange c.out placedBytes a ∨ ∃ q ∈ [(g 30, c.blk)], InRange q.1 q.2 a :=
      fun a ⟨q, hq', rest⟩ => by
        simp only [bytesC, mk, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact .inl (inRange_of_lim (region0 hrs hA) (by simp [fsz])
            (hA.wf.noWrap 0 _ _ (region0 hrs hA)) rest)
        · exact .inr (.inr ⟨_, hq, inRange_of_lim h12 (Nat.le_refl _)
            (hA.wf.noWrap 12 _ _ h12) rest⟩)
    have hj8 : c.lp + BitVec.ofNat 64 j =
        c.lp + BitVec.ofNat 64 (8 * (j / 8)) + BitVec.ofNat 64 (j % 8) := by
      rw [addr_add, Nat.div_add_mod]
    rw [show E.mem0 = st.data.dmem from rfl, same_clean he hA hrt0 hd (lanes_clean he) hlf hlo hj,
      hlane _ (by omega), hj8]
    exact bytes_of_wordAt (x := c.lanes[j / 8].toBitVec) (he.lanesAt (j / 8) (by omega)) _
      (Nat.mod_lt _ (by decide))
  intro i hi
  rw [hm.mem 12 _ _ h12 i hi]
  unfold memByte
  rw [hspl i hi, spliced_getElem? _ _ hle (by rw [he.len]; exact hi)]
  by_cases h1 : 2 * c.cc.val ≤ i ∧ i < 2 * c.cc.val + 8
  · rw [spliceW, ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨h1.1, by omega⟩), outputValue_getElem? _ (by omega)]
    show some (Sym.byteOf (E.load 2 0 8) (i - 2 * c.cc.val)) = _
    rw [byteOf_load (by omega) (Nat.le_refl 8), hb2, Nat.zero_add, lanes_byte _ (by omega),
      Option.getD_some]
  · by_cases h2 : 2 * c.cc.val + 8 ≤ i ∧ i < 2 * c.cc.val + 16
    · rw [spliceW, ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), outputValue_getElem? _ (by omega)]
      show some (Sym.byteOf (E.load 2 8 8) (i - (2 * c.cc.val + 8))) = _
      rw [byteOf_load (by omega) (Nat.le_refl 8), hb2,
        show 8 + (i - (2 * c.cc.val + 8)) = i - 2 * c.cc.val by omega, lanes_byte _ (by omega),
        Option.getD_some]
    · by_cases h3 : 2 * c.cc.val + 16 ≤ i ∧ i < 2 * c.cc.val + 20
      · rw [spliceW, ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_left_of_eq_true _ _ (eq_true h3),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
          outputValue_getElem? _ (by omega)]
        show some (Sym.byteOf (E.load 2 16 4) (i - (2 * c.cc.val + 16))) = _
        rw [byteOf_load (by omega) (by decide), hb2,
          show 16 + (i - (2 * c.cc.val + 16)) = i - 2 * c.cc.val by omega, lanes_byte _ (by omega),
          Option.getD_some]
      · rw [spliceW, ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact hP.bytes i hi

/-- **The splice, the fills, the second `malloc(16 n)`**: its return at `allocB`. -/
theorem bytes_step (hE : c.E.Ok) (hbud : c.E.rt.budget ≤ c.S) (he : Entry c) (w : WalkSet c.cc.val) (hp : Placed code k)
    (hnext : ∀ g st, At2 k c.m0 fsz (Out c) noH (allocB c.cc.val) (Pb c) g st (rtRel c.σ.own) → Goal c st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) noH (bytesC c.cc.val) (Py c) g st (rtRel c.σ.own)) : Goal c st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hok, hcv, hrsp, hrdi, -⟩ := w.ok
  have hrs : (bytesC c.cc.val).rs = baseRs ++ [(30, 16 * nOf c.cc.val)] := rfl
  have hlab : (bytesC c.cc.val).labels = baseLabels := rfl
  obtain ⟨-, -, -, -, -, -, h21, -⟩ := cut_ghosts hrs hlab hA
  have hP := hA.p
  obtain ⟨σ', hrt0⟩ := hP.rt
  have hq : (g 30, c.blk) ∈ [(g 30, c.blk)] := List.mem_singleton_self _
  have hn := nOf_le c.cc
  have hcl := c.cc.isLt
  set E := (bytesC c.cc.val).envAt k g st.data with hV
  have h12 : E.regions[12]? = some (g 30, c.blk) := rfl
  have hbytes : ∀ i < c.blk, E.mem0.get? (E.base 12 + BitVec.ofNat 64 i) =
      (priorBytes c.prior)[i]? := fun i hi => by rw [Env.base_eq h12]; exact hP.bytes i hi
  obtain ⟨f0, f1, f2, f3⟩ := fills_eval hbytes he.len
  have hin := cut_in hE he hrs hlab rfl hA hrt0 (fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact ⟨rfl, hq⟩) (by simp [bytesC, mk, dirtyAll])
  refine At2.walkE hE hp hA hin w.hY ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb : rspOf st1.data = c.base := by rw [rsp_of hrs hA hm hrsp]; exact BitVec.add_zero _
  have hk1 : KeptOff c.σ.own c.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hrt1 : RtNow c σ' [(g 30, c.blk)] st1.data := by
    refine RtNow.leaf hA hrt0 hm (callOk2_within hok) fun q hq' b n hb' => ?_
    simp only [limB, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact frame_writes he hrs hA hrt0 _ (List.mem_singleton_self _) b n hb'
    · have h' := hb'
      change E.regions[12]? = _ at h'
      rw [h12] at h'
      cases h'
      refine ⟨by simp only [Call.blk, Call.n, nOf]; omega, writes_safe he hrs hA hrt0 (r := 12)
        (.inr (.inr fun b n hb2 => ?_)) hb'⟩
      change E.regions[12]? = _ at hb2
      rw [h12] at hb2
      cases hb2
      exact hq
  have hspl := splice_at he w hA hrt0 hm
  have hrdi' : (reg st1.data .rdi).toNat = c.blk := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdi]
    show (BitVec.ofNat 64 (16 * nOf c.cc.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Eventually.bindR (At2.callR hA hm hpc (hE.mallocFn hbud σ').spec
    ⟨⟨he.rtPre_call hrt1 hb hk1, by rw [hrdi']; simp only [Call.blk, Call.n]; omega,
      (by call_rule hm.df.trans hP.df)⟩, fun q hq => he.pin.stk q (he.scratch_sub hb hq)⟩ rfl
    (σ := fillσ c.cc.val) (res := [(.rax, 31)]) (resM := []) (p := 13) (lim := limB c.cc.val)
    (clim := []) (cp := []) (H' := noH) (P' := Pb c)
    (Rc := rtFoot c σ' st1.data (fun _ ↦ False)) hok
    fun st2 ⟨⟨σ'', hal⟩, hdf2⟩ => ?_) fun st2 h => hnext _ _ h
  rw [hrdi'] at hal
  set g' := gC (fillσ c.cc.val) [(.rax, 31)] [] E st2.data with hg'
  have g30 : g' 30 = g 30 := gC_keep rfl rfl
  have g21 : g' 21 = g 21 := gC_keep rfl rfl
  have g31 : g' 31 = reg st2.data .rax := by simp [hg', gC]
  have g32 : g' 32 = (partB c.cc.val).eval E := rfl
  have g33 : g' 33 = (partA c.cc.val).eval E := rfl
  have g34 : g' 34 = (fillA c.cc.val).eval E := rfl
  have g35 : g' 35 = (fillB c.cc.val).eval E := rfl
  have hso := hal.1.2.2.2.1
  -- the copy is none of `malloc`'s footprint
  have hspl2 : Spl c (g 30) st2.data := fun i hi => by
    rw [← hspl i hi]
    refine hso _ fun h => ?_
    rcases h with h | h | h | h
    · exact (hrt1.safe hq hi).1 h
    · exact he.not_scratchRet_of_heapish (hrt1.heapish hq i hi)
        (he.scratch_sub hb (scratchRet_of_scratch h))
    · exact h
    · have := (hrt1.handed _ hq).1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine ⟨callEff_regs he hrt1 hb hk1 (fun _ h => h.elim) (fun _ _ _ _ h => h)
      hso hal.1.1.2 hal.1.1.1
      (regsOk_base he hrs hlab hA [(g 30, c.blk)] fun r hr b n hb' => by
        have hr13 : r < 13 := by
          refine Classical.byContradiction fun h => ?_
          change ((bytesC c.cc.val).regions g)[r]? = _ at hb'
          rw [Cut.regions_get, List.getElem?_eq_none (by
            rw [show (bytesC c.cc.val).rs.length = 13 from rfl]; omega)] at hb'
          simp at hb'
        obtain rfl : r = 12 := by omega
        rw [h12] at hb'
        cases hb'
        exact hq)
      (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    bounds_ok he (by rw [base6 (B := allocB c.cc.val) (more := [(30, 16 * nOf c.cc.val)]) rfl,
      g21, h21]),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => h.elim),
    ⟨hdf2, by rw [g30]; exact hP.a0, ⟨by rw [g35, f0], by rw [g32, f1], by rw [g33, f2],
      by rw [g34, f3]⟩, by rw [g30]; exact hspl2, ⟨σ'', ?_⟩⟩⟩
  rw [g30, g31]
  rcases hal.2.1 with ⟨h0, hlive⟩ | ⟨h0, hH, -, hlive⟩
  · exact .inl ⟨h0, RtNow.same hrt1 hk1 (fun _ h => h.elim) hal.1 hlive.1 hal.2.2, hlive.2⟩
  · exact .inr ⟨h0, RtNow.alloc he hrt1 hk1 hal.1 hH hlive hal.2.2⟩

/-! ## After the second `malloc` -/

/-- **After the second `malloc`**: an allocation failure on a null pointer, else the result's
block (region 13, born) at `copyC`. -/
theorem allocB_step (hE : c.E.Ok) (he : Entry c) (w : WalkSet c.cc.val) (hp : Placed code k)
    (hnext : ∀ g st, At2 k c.m0 fsz (Out c) noH (copyC c.cc.val) (Pp c) g st (rtRel c.σ.own) → Goal c st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) noH (allocB c.cc.val) (Pb c) g st (rtRel c.σ.own)) : Goal c st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hok, hcv, -⟩ := w.ok
  have hrs : (allocB c.cc.val).rs = baseRs ++ [(30, 16 * nOf c.cc.val)] := rfl
  have hlab : (allocB c.cc.val).labels = baseLabels := rfl
  obtain ⟨-, -, -, -, -, -, h21, -⟩ := cut_ghosts hrs hlab hA
  have hP := hA.p
  have hn := nOf_le c.cc
  have hblk0 : 0 < c.blk := by simp only [Call.blk, Call.n]; omega
  have hin : (allocB c.cc.val).In (c.E.Rd st.data.dmem) (c.E.Wr st.data.dmem) g := by
    obtain ⟨σ0, h0⟩ := hP.rt
    exact h0.elim (fun h0 => cut_in hE he hrs hlab rfl hA h0.2.1 (fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact ⟨rfl, List.mem_singleton_self _⟩) (by simp [allocB, mk, dirtyAll]))
      fun h0 => cut_in hE he hrs hlab rfl hA h0.2 (fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact ⟨rfl, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩) (by simp [allocB, mk, dirtyAll])
  refine At2.walkE hE hp hA hin w.hB ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr (handle_alloc hE hpc (stop_rdi hm (alloc_stop c.cc).2 w.hB)
        (let ⟨_, h⟩ := hP.rt; (h.resolve_right fun h => h.1 ((cond_nz hc.1).mpr rfl)).2.2))), fun st' ⟨hm, hc, hpc⟩ => ?_,
      trivial⟩
  set E := (allocB c.cc.val).envAt k g st.data with hV
  have hb0 : g 31 ≠ 0 := fun h0 => absurd ((cond_nz hc.1).mp h0) (by decide)
  obtain ⟨σ', hrt⟩ := hP.rt
  have hrt0 : RtNow c σ' [(g 31, c.blk), (g 30, c.blk)] st.data :=
    (hrt.resolve_left fun h => hb0 h.1).2
  have hW := edgeOk2_within hok
  have hrt1 := RtNow.leaf hA hrt0 hm hW (frame_writes he hrs hA hrt0)
  have hg : ∀ j, gOf [] E j = g j := fun j => gOf_keep rfl
  have hq31 : (g 31, c.blk) ∈ [(g 31, c.blk), (g 30, c.blk)] := List.mem_cons_self
  have hq30 : (g 30, c.blk) ∈ [(g 31, c.blk), (g 30, c.blk)] :=
    List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hH := hrt1.handed _ hq31
  have hheap := hrt1.heapish hq31
  -- the two blocks are apart: both live
  have hap : Apart (g 31) c.blk (g 30) c.blk := by
    have hd := hrt1.at'.2.1.2.1
    unfold LiveDisjoint at hd
    rw [hrt1.live] at hd
    simp only [List.cons_append, List.pairwise_cons] at hd
    exact hd.1 _ List.mem_cons_self
  have hso := hm.sameOutside_within hA.wf hW
  exact hnext _ _ (At2.next (B := copyC c.cc.val) hA hm hpc hok
    (fresh2_new (p := 13) rfl (List.mem_cons_of_mem _ (List.mem_singleton_self 13)) (b := g 31)
      (n := c.blk) rfl
      hH.1 hH.2.1 (fun r2 b2 n2 hne hr2 _ => by
        have hr14 : r2 < 14 := by
          refine Classical.byContradiction fun h => ?_
          rw [Cut.regions_get, List.getElem?_eq_none (by
            rw [show (copyC c.cc.val).rs.length = 14 from rfl]; omega)] at hr2
          simp at hr2
        rcases Nat.lt_or_ge r2 12 with hr12 | hr12
        · have hr2' : E.regions[r2]? = some (b2, n2) := by
            change ((allocB c.cc.val).regions g)[r2]? = _
            rw [← regions_base_eq hrs (B' := copyC c.cc.val)
              (more' := [(30, 16 * nOf c.cc.val), (31, 16 * nOf c.cc.val)]) rfl hg hr12]
            exact hr2
          exact apart_of_heapish hblk0 (base_pos hrs hr12 hr2') hheap
            (base_clean he hrs hlab hA hr12 hr2')
        · obtain rfl : r2 = 12 := by omega
          have : ((copyC c.cc.val).regions (gOf [] E))[12]? = some (g 30, c.blk) := rfl
          rw [this] at hr2
          cases hr2
          exact hap)
      (fun i hi => (hheap i hi).elim (fun h => .inl (.inl h))
        fun h => .inr (Option.isNone_iff_eq_none.mp h)))
    (fun q hq => by cases hq)
    (bounds_ok he (by rw [base6 (B := copyC c.cc.val)
      (more := [(30, 16 * nOf c.cc.val), (31, 16 * nOf c.cc.val)]) rfl, hg, h21]))
    (covered_cov (fun _ _ => rfl) hcv fun _ h => h)
    ⟨hm.df.trans hP.df, by rw [hg]; exact hP.a0, by rw [hg]; exact hb0,
      by unfold Fills; rw [hg, hg, hg, hg]; exact hP.fills,
      fun i hi => by
        rw [hg, hso _ (not_inLim_frame he hrs hA ((hrt0.heapish hq30) i hi))]
        exact hP.spl i hi,
      σ', by rw [hg, hg]; exact hrt1⟩)

/-! ## The copy and the result -/

/-- **The cells copied to the result's block, the result's words written** (`tailC`). -/
theorem copy_step (hE : c.E.Ok) (he : Entry c) (w : WalkSet c.cc.val) (hp : Placed code k)
    (hnext : ∀ g st, At2 k c.m0 fsz (Out c) noH (tailC c.cc.val) (Pt c) g st (rtRel c.σ.own) → Goal c st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) noH (copyC c.cc.val) (Pp c) g st (rtRel c.σ.own)) : Goal c st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hok, hcv, hcw, hout, -⟩ := w.ok
  have hrs : (copyC c.cc.val).rs =
      baseRs ++ [(30, 16 * nOf c.cc.val), (31, 16 * nOf c.cc.val)] := rfl
  have hlab : (copyC c.cc.val).labels = baseLabels := rfl
  obtain ⟨-, -, -, -, -, -, h21, -⟩ := cut_ghosts hrs hlab hA
  have hP := hA.p
  have hn := nOf_le c.cc
  have hcl := c.cc.isLt
  have hk : keccakValueBytes = 20 := rfl
  obtain ⟨σ', hrt0⟩ := hP.rt
  have hq31 : (g 31, c.blk) ∈ [(g 31, c.blk), (g 30, c.blk)] := List.mem_cons_self
  have hin := cut_in hE he hrs hlab rfl hA hrt0 (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨rfl, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
      · exact ⟨rfl, List.mem_cons_self⟩) (by simp [copyC, mk, dirtyAll])
  refine At2.walkE hE hp hA hin w.hP ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := (copyC c.cc.val).envAt k g st.data with hV
  have h1 : E.regions[1]? = some (c.out, 56) := region1 hrs hA
  have h12 : E.regions[12]? = some (g 30, c.blk) := rfl
  have h13 : E.regions[13]? = some (g 31, c.blk) := rfl
  have hrt1 : RtNow c σ' [(g 31, c.blk), (g 30, c.blk)] st'.data := by
    refine RtNow.leaf hA hrt0 hm (edgeOk2_within hok) fun q hq b n hb => ?_
    simp only [limC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact frame_writes he hrs hA hrt0 _ (List.mem_singleton_self _) b n hb
    · have h' := hb
      change E.regions[1]? = _ at h'
      rw [h1] at h'
      cases h'
      exact ⟨Nat.le_refl _, writes_safe he hrs hA hrt0 (.inr (.inl rfl)) hb⟩
    · have h' := hb
      change E.regions[13]? = _ at h'
      rw [h13] at h'
      cases h'
      refine ⟨Nat.le_refl _, writes_safe he hrs hA hrt0 (r := 13)
        (.inr (.inr fun b n hb2 => ?_)) hb⟩
      change E.regions[13]? = _ at hb2
      rw [h13] at hb2
      cases hb2
      exact hq31
  have hg : ∀ j, gOf [] E j = g j := fun j => gOf_keep rfl
  have hle : 2 * c.cc.val + keccakValueBytes ≤ 16 * c.prior.length := by
    rw [he.len, hk]; simp only [Call.n, nOf]; omega
  -- the result's block: the copy's bytes
  have hspl : Spl c (g 31) st'.data := by
    intro i hi
    obtain ⟨x, hx⟩ : ∃ x, (spliced c.prior c.lanes (2 * c.cc.val))[i]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [spliced_length _ _ hle, he.len]; exact hi)⟩
    rw [hm.mem 13 _ _ h13 i hi]
    unfold memByte
    rw [hcw i hi]
    show some (Sym.byteOf (E.load 12 (8 * (i / 8)) 8) (i % 8)) = _
    rw [byteOf_load (Nat.mod_lt _ (by decide)) (Nat.le_refl 8), Env.base_eq h12, Nat.div_add_mod]
    show some ((st.data.dmem.get? (g 30 + BitVec.ofNat 64 i)).getD 0) = _
    rw [hP.spl i hi, hx, Option.getD_some]
  -- the result's words
  have word : ∀ o v, (o, v) ∈ outWords c.cc.val → o + 8 ≤ 56 →
      WordAt st'.data.dmem (c.out + BitVec.ofNat 64 o) 8 (v.eval E).toNat := fun o v hov ho => by
    refine wordAt_of_bytes fun t ht => ?_
    rw [addr_add, hm.mem 1 _ 56 h1 (o + t) (by omega)]
    unfold memByte
    rw [hout _ hov t ht]
  have lit : ∀ v, v < 2 ^ 64 → ((Sym.lit v).eval E).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have m3 : (24, Sym.var 35) ∈ outWords c.cc.val :=
    (List.getElem_mem (l := outWords c.cc.val) (n := 3) (by simp [outWords]) :)
  have m4 : (32, Sym.var 32) ∈ outWords c.cc.val :=
    (List.getElem_mem (l := outWords c.cc.val) (n := 4) (by simp [outWords]) :)
  have m5 : (40, Sym.var 33) ∈ outWords c.cc.val :=
    (List.getElem_mem (l := outWords c.cc.val) (n := 5) (by simp [outWords]) :)
  have m6 : (48, Sym.var 34) ∈ outWords c.cc.val :=
    (List.getElem_mem (l := outWords c.cc.val) (n := 6) (by simp [outWords]) :)
  have hcap : WordAt st'.data.dmem c.out 8 c.n := by
    have h := word 0 (.lit (nOf c.cc.val))
      (List.getElem_mem (l := outWords c.cc.val) (n := 0) (by simp [outWords])) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, lit _ (by omega)] at h
  have hptr : WordAt st'.data.dmem (c.out + 8#64) 8 (g 31).toNat := by
    have h := word 8 (.ptr 13 0)
      (List.getElem_mem (l := outWords c.cc.val) (n := 1) (by simp [outWords])) (by decide)
    have hv : (Sym.ptr 13 0).eval E = g 31 := by
      show E.base 13 + BitVec.ofInt 64 0 = g 31
      rw [Env.base_eq h13, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rwa [hv] at h
  have hlen : WordAt st'.data.dmem (c.out + 16#64) 8 c.n := by
    have h := word 16 (.lit (nOf c.cc.val))
      (List.getElem_mem (l := outWords c.cc.val) (n := 2) (by simp [outWords])) (by decide)
    rwa [lit _ (by omega)] at h
  have hfills : ∀ i (hi : i < 4), WordAt st'.data.dmem (c.out + BitVec.ofNat 64 (24 + 8 * i)) 8
      c.F[i].toNat := by
    obtain ⟨e35, e32, e33, e34⟩ := hP.fills
    intro i hi
    match i, hi with
    | 0, _ =>
      have h := word 24 (.var 35) m3 (by decide)
      rw [show (Sym.var 35).eval E = g 35 from rfl, e35] at h
      exact h
    | 1, _ =>
      have h := word 32 (.var 32) m4 (by decide)
      rw [show (Sym.var 32).eval E = g 32 from rfl, e32] at h
      exact h
    | 2, _ =>
      have h := word 40 (.var 33) m5 (by decide)
      rw [show (Sym.var 33).eval E = g 33 from rfl, e33] at h
      exact h
    | 3, _ =>
      have h := word 48 (.var 34) m6 (by decide)
      rw [show (Sym.var 34).eval E = g 34 from rfl, e34] at h
      exact h
  exact hnext _ _ (At2.next (B := tailC c.cc.val) hA hm hpc hok (fresh2_none (Nat.le_of_eq rfl))
    (fun q hq => by cases hq)
    (bounds_ok he (by rw [base6 (B := tailC c.cc.val)
      (more := [(30, 16 * nOf c.cc.val), (31, 16 * nOf c.cc.val)]) rfl, hg, h21]))
    (covered_cov (fun _ _ => rfl) hcv fun _ h => h)
    ⟨hm.df.trans hP.df, by rw [hg]; exact hP.a0, by rw [hg]; exact hP.b0, by rw [hg]; exact hspl,
      hcap, by rw [hg]; exact hptr, hlen, hfills, σ', by rw [hg, hg]; exact hrt1⟩)

end

end ProverX64V3Clmul.Execute.PlaceValue
