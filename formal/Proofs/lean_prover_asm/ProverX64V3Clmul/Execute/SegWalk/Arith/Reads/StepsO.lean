module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsC
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Born
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsP

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the overlay cell and the push

The steps of a cell not its own, after `over`:

- `O1`, `O3`: after `over`, to its cell (`C1v`, `C2v`), the overlay bucket's cell born as region 3
  (`over_born`, in the overlay's block, `SegHeld.overBucket`); the own range's ends and `used`;
- `Q1`, `Q2`: `over` again (`over_call_fr`), to the cell born as region 3 (`O2`, `O4`);
- `O2`, `O4`: the cell's count raised (`SegHeld.countOver`, `Seg.writeH`), the push's
  `nbump`, length and room;
- `G1`, `G2`: the push's slot, born as region 3 in the pending counts' block (`push_slot`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.ReadK (afterOver)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- A base plus `8 v`, `v` the ghost holding `sz`. -/
theorem add8_eval [Kraken.Labels] {env : Env} {base : Sym} {p : BitVec 64} {v sz : Nat}
    (hb : base.eval env = p) (hv : env.vars v = BitVec.ofNat 64 sz) :
    (mkAdd64 base (mkBin .mul .W64 (.var v) (.lit 8))).eval env = p + BitVec.ofNat 64 (8 * sz) := by
  rw [eval_mkAdd64, eval_mkBin, hb]
  congr 1
  simp only [Sym.eval, hv]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

/-- `c`'s count raised (`cnt1`, `u32`) as a number. -/
theorem cnt1_eval [Kraken.Labels] {env : Env} {x : Nat}
    (h : (Sym.load 3 24 4).eval env = BitVec.ofNat 64 x) (hx : x + 1 < 2 ^ 32) :
    ((cnt1 3).eval env).toNat = x + 1 := by
  have h' : env.load 3 24 4 = BitVec.ofNat 64 x := h
  simp only [cnt1, Sym.eval, h', BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `nbump`, zero-extended, as a number. -/
theorem nbumpS_eval [Kraken.Labels] {env : Env} {x : Nat}
    (h : (Sym.load 1 265 1).eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 8) :
    nbumpS.eval env = BitVec.ofNat 64 x := by
  have h' : env.load 1 265 1 = BitVec.ofNat 64 x := h
  apply BitVec.eq_of_toNat_eq
  simp only [nbumpS, Sym.eval, h', UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat]
  omega

/-- The pending counts' fullness test, `len != cap`, as `full`. -/
theorem full_iff [Kraken.Labels] {env : Env} {x y : Sym} {full : Bool}
    (h : (SBool.not (.cmp .eq .W64 x y)).eval env = !full) :
    full = true ↔ x.eval env = y.eval env := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq] at h
  cases full <;> simp_all

/-- `cntOver` keeps the pending counts, `nbump`, the own ranges and the g-powers. -/
theorem cntOver_fields (t : SegMem GPow) (c : Nat) :
    (cntOver t c).seg.pending = t.seg.pending ∧ (cntOver t c).seg.nbump = t.seg.nbump ∧
      (cntOver t c).seg.own = t.seg.own ∧ (cntOver t c).mem.g = t.mem.g := by
  unfold cntOver SegMem.setSlot
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **`over`'s cell after `ensure`** of a cell not its own: its slot's. -/
theorem over_slot {T : Type} {t : SegMem T} {c : Nat} (h : t.own c = false) :
    ((t.ensure c).over c).1 = (t.slot c).1 := by
  have h1 : (t.ensure c).own c = false := h
  rw [← slot_ensure t c c]
  simp only [SegMem.slot, h1, Bool.false_eq_true, ↓reduceIte]

/-- The cell at a word copied to memory reading the same. -/
theorem cellAt_same {d d' : DataMem} {a : BitVec 64} {x : ProverAsm.Model.Execute.Cell}
    (h : CellAt d a x) (he : ∀ p, d'.get? p = d.get? p) : CellAt d' a x :=
  ⟨h.c0.of_agree fun _ _ ↦ he _, h.c1.of_agree fun _ _ ↦ he _, h.c2.of_agree fun _ _ ↦ he _,
    h.count.of_agree fun _ _ ↦ he _, h.state.of_agree fun _ _ ↦ he _⟩

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

variable {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} {d : MachineData}

/-- RSP after a leaf whose RSP is the frame's `8`: `R`. -/
theorem rsp_leaf {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k A Q g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : rspOf st'.data = r.c.R := by
  show st'.data.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [(base_fs (k := k) hrs).1, hA.p.1.base]
  exact BitVec.sub_add_cancel _ _

/-- **A frame word below the rows' area** (`o + 8 ≤ 1160` of region 0): frame bytes off the
rows. -/
theorem frame_off (P : r.Pre) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    {g : Nat → BitVec 64} (hg : Gh r.c r.isXor r.aa r.ab r.ac g) {dd : MachineData} {o : Nat}
    (ho : o + 8 ≤ 1160) {b : BitVec 64} {sz : Nat}
    (hb : (A.envAt k g dd).regions[0]? = some (b, sz)) {p : BitVec 64}
    (h1 : b.toNat + o ≤ p.toNat) (h2 : p.toNat < b.toNat + (o + 8)) :
    InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p := by
  rw [regions_gh (k := k) hrs hg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨h8, e8, hnw⟩ := frame_bounds P
  rw [e8] at h1 h2
  refine ⟨show InRange (r.c.R - 8#64) 2808 p from
    inRange_nat (by rw [e8]; omega) (by rw [e8]; omega), fun hr ↦ ?_⟩
  have := frame_nat P (o := 1152) (k := 304) (by decide) (by decide) (rowsArea_wide hr)
  omega

/-- **An overlay bucket's cell, born as a cut's region 3** (`rsFS ++ [(63, 32)]`, the ghost 63
the cell's address, `over`'s result in the cut's tables): `Fresh2`. -/
theorem over_born (P : r.Pre) {B : Cut2} (hrs : B.rs = rsFS ++ [(63, 32)]) (hborn : 3 ∈ B.born)
    {g' : Nat → BitVec 64} (hg : Gh r.c r.isXor r.aa r.ab r.ac g')
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d) (hr : rspOf d = r.c.R) (hdf : d.df = false) {c : Nat}
    (ho : OverAt hc c (g' 63)) : Fresh2 r.m d r.O B g' 3 := by
  obtain ⟨i, hi, hf, -, hx⟩ := ho
  have Hd := (Seg.on P hs hr hdf).held
  obtain ⟨ob, L, o, hqB, -, hnwq, hoL, hoff⟩ := Hd.overBucket hi hf
  have e8 : ∀ j, g' 63 + BitVec.ofNat 64 j = ob + BitVec.ofNat 64 (o + (8 + j)) := fun j ↦ by
    rw [hx, BitVec.add_assoc, ← BitVec.ofNat_add, hoff]
  have h63 : g' 63 = ob + BitVec.ofNat 64 (o + 8) := by
    have := e8 0
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hsub : ∀ q, InRange (g' 63) 32 q → InRange ob L q := fun q hq ↦
    inRange_of_off hnwq (o := o + 8) (k := 32) (by omega) (by rw [← h63]; exact hq)
  have hnw : NoWrap (g' 63) 32 := by
    unfold NoWrap at hnwq ⊢
    rw [h63, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine fresh_born P hrs (by rw [hrs]; rfl) hborn hg hs hr hdf (b := g' 63) (n := 32)
    (by simp [Cut.regions, hrs, rsFS]) (by decide) (List.mem_append_right _ hqB) hsub hnw
    (fun j hj ↦ by rw [e8]; exact (Hd.live _ hqB).2.1 _ (by omega))
    (fun j hj ↦ out_blocks hs ⟨_, hqB, hsub _ (inRange_off0 hj)⟩)
    fun q _ _ h3 h4 _ ↦ absurd h4 (by omega)

/-- **A call of `over` from a cut to a cut whose region 3 is the bucket's cell** (born, the
ghost 63 `over`'s result, RAX): `over_call` with the cell `Fresh2`. -/
theorem over_call_fr (H : r.Hyp ρ k) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : r.At k A Q g st)
    (hArs : A.rs = rsFS ++ []) (hAb : A.born = []) (hBrs : B.rs = rsFS ++ [(63, 32)])
    (hBborn : 3 ∈ B.born) (hBb : B.bounds = bds) (hBal : B.aliases = [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel B.i)) {v : Nat}
    (hok : callOk2 [] [(.rax, 63)] [] A B 3 S limR climS [] = true)
    (hcov : (A.dirty ++ limR ++ climS).all (covered [] (exOf [(.rax, 63)] []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    (hrsi : S.reg .rsi = some (.un .trunc .W32 (.var v))) {sc : SegMem GPow}
    {X : SegHdrs → Prop} (hS : r.Seg sc X st.data) (hsr : SegMem.SameRanges r.s sc) {c : Nat} (hc : ((g v).setWidth 32).toNat = c)
    (hQ : ∀ g' d2, Gh r.c r.isXor r.aa r.ab r.ac g' → (∀ j, j ≠ 63 → g' j = g j) →
      r.Seg (sc.over c).2 (fun h ↦ OverF sc c 63 g' h d2) d2 → Q' g' d2) :
    Eventually ρ.tr (fun st2 ↦ (∃ g', r.At k B Q' g' st2) ∨ ρ.Stp st2) st1 := by
  have hc1 : u32Arg st1.data .rsi = c := (u32_trunc hm hrsi).trans hc
  refine seg_call_fr H hA hArs hAb hBrs hBb hBal hArsp hm hpc hok hcov hrsp (off := 0) hrdi
    (by decide) hS (post := fun m ↦ (sc.over (u32Arg m .rsi)).2)
    (ret := fun _ m h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
      h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
      CellAt m'.dmem (reg m' .rax) (sc.over (u32Arg m .rsi)).1)
    (fun m ↦ (ProverX64V3Clmul.Execute.SegWalk.ReadK.over_fields sc _).2.1)
    (fun σ h tb m hPc hrdi' hr he hg _ ↦ by
      have e : reg m .rdi = r.c.sa := by
        rw [hrdi', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      have hsp := H.over σ h sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tb m
      beta_reduce at hsp
      rw [e] at hsp
      exact hsp ⟨hPc, H.hin.segIn hr hsr.1 hsr.reads hg he⟩)
    (fun g' d2 hg' _ hres hr2 hdf2 hS' ↦ by
      have hx' : g' 63 = reg d2 .rax := hres .rax 63 (by simp)
      obtain ⟨-, σ3, h3, tb3, hs3, -, i, hi, hf, hkey, hrax, -⟩ := hS'
      exact over_born H.pre hBrs hBborn hg' hs3 hr2 hdf2 ⟨i, hi, hf, hkey, by rw [hx', hrax]⟩)
    fun g' d2 hg' hkeep hres hS' ↦ hQ g' d2 hg' (fun j hj ↦ hkeep j (by simp [Ne.symm hj])) ?_
  have hx' : g' 63 = reg d2 .rax := hres .rax 63 (by simp)
  rw [hc1] at hS'
  obtain ⟨hown, σ3, h3, tb3, hs3, -, i, hi, hf, hkey, hrax, hcell⟩ := hS'
  exact ⟨hown, σ3, h3, tb3, hs3, ⟨i, hi, hf, hkey, by rw [hx', hrax]⟩,
    by rw [hx']; exact hcell⟩

/-- **After `over`, to its cell** (`O1` to `C1v`, `O3` to `C2v`): the walk's leaf writing nothing,
the cell (ghost 46) born as region 3 at the ghost 63, the own range's ends (40, 41) and `used`
(`u`) as the model's. -/
theorem over_edge (H : r.Hyp ρ k) {A B : Cut2} {t : SegMem GPow} {c v u : Nat}
    {Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : r.At k A (r.QO t c) g st) (hArs : A.rs = rsFS ++ [])
    (hAd : A.dirty = dirtyRs ++ A.born.map (bornDirty A.rs))
    (hBrs : B.rs = rsFS ++ [(63, 32)]) (hBb : B.bounds = bds) (hBborn : 3 ∈ B.born)
    (hBal : B.aliases = []) (hown0 : t.seg.own = r.s.seg.own) (hv : g v = BitVec.ofNat 64 c)
    (hc32 : c < 2 ^ 32) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 3 S A.dirty = true) (hcov : dirtyRs.all (covered σ [] A B) = true)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (h40 : σ.lookup 40 = some (.load 1 224 4)) (h41 : σ.lookup 41 = some (.load 1 228 4))
    (h63 : σ.lookup 63 = some (.var 46)) (hu : σ.lookup u = some (usedS v))
    (hnw : writesWithin S [] = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hQ : ∀ g', (∀ j, σ.lookup j = none → g' j = g j) → r.QCv t c u g' st1.data →
      Q' g' st1.data) :
    r.At k B Q' (gOf σ (A.envAt k g st.data)) st1 := by
  have P := H.pre
  obtain ⟨hg, hdf, hoc, hownS, σc, hc, tbc, hs, hXo, hXc⟩ := hA.p
  have hsame := same_nw hA hm hnw
  have hs1 := hs.of_same hsame
  have hr1 := rsp_leaf hArs hA hm hrsp
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  set g' := gOf σ (A.envAt k g st.data) with hg'def
  have hg' : Gh r.c r.isXor r.aa r.ab r.ac g' := gh_of (k := k) (A := A) (d := st.data) hσ hg
  have hlk : ∀ {j : Nat} {e : Sym}, σ.lookup j = some e → g' j = e.eval (A.envAt k g st.data) :=
    fun {j e} h ↦ by rw [hg'def, gOf, sv, h]; rfl
  have e63 : g' 63 = g 46 := hlk h63
  have L := segLoads (env := A.envAt k g st.data) hs.held
    ((base_fs (k := k) (B := A) hArs).2.1.trans hg.sa)
  have hown1 : ((t.ensure c).over c).2.seg.own = t.seg.own := hownS.trans hown0.symm
  have hused : ((t.ensure c).over c).2.seg.used = max t.seg.used (c + 1) :=
    (ProverX64V3Clmul.Execute.SegWalk.ReadK.over_fields (t.ensure c) c).2.2.2.2.1
  obtain ⟨-, -, -, -, -, hu64, -⟩ := L.lt
  rw [hused] at hu64
  have eu : g' u = BitVec.ofNat 64 (max t.seg.used (c + 1)) := by
    rw [hlk hu, usedS_eval (c := c) (u := max t.seg.used (c + 1)) hv (by rw [L.used, hused])
      (by omega) hu64, max_assoc, max_self]
  have hO : OverAt hc c (g' 63) := by rw [e63]; exact hXo
  have hC : CellAt st1.data.dmem (g' 63) ((t.ensure c).over c).1 := by
    rw [e63]; exact cellAt_same hXc hsame
  refine next P hA hm hpc hok hcov hAd hBrs hBb hσ
    (over_born P hBrs hBborn hg' hs1 hr1 hdf1 hO) (no_al hBal)
    (hQ g' (fun j hj ↦ gOf_keep hj) ⟨hoc, ⟨hownS, σc, hc, tbc, hs1, ⟨hO, hC⟩⟩, ?_, ?_, eu⟩)
  · rw [hlk h40, L.lo1, hown1]
  · rw [hlk h41, L.hi1, hown1]

/-- **The push's slot** (`G1` to `H1`, `G2` to `H2`): the walk's leaf writing nothing, the
pending counts' pointer (ghost 49) and the slot `len` (61), born as region 3 in their block. -/
theorem push_slot (H : r.Hyp ρ k) {A B : Cut2} {sc : SegMem GPow}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : r.At k A Q g st) (hS : r.Seg sc (PushF sc false g) st.data) (hArs : A.rs = rsFS ++ [])
    (hAd : A.dirty = dirtyRs ++ A.born.map (bornDirty A.rs))
    (hBrs : B.rs = rsFS ++ [(61, 8)]) (hBb : B.bounds = bds) (hBborn : 3 ∈ B.born)
    (hBal : B.aliases = pendAl 48) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [(49, .load 1 56 8), (61, pendS)] A B 3 S A.dirty = true)
    (hcov : dirtyRs.all (covered [(49, .load 1 56 8), (61, pendS)] [] A B) = true)
    (hnw : writesWithin S [] = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hQ : ∀ g', (∀ j, j ≠ 49 → j ≠ 61 → g' j = g j) →
      r.Seg sc (fun h ↦ PushF sc false g' h ∧ g' 49 = h.x.pending.ptr ∧
        g' 61 = h.x.pending.ptr + BitVec.ofNat 64 (8 * sc.seg.pending.size)) st1.data →
      Q' g' st1.data) :
    r.At k B Q' (gOf [(49, .load 1 56 8), (61, pendS)] (A.envAt k g st.data)) st1 := by
  have P := H.pre
  obtain ⟨hg, hdf, -⟩ := hA.p
  obtain ⟨hownS, σc, hc, tbc, hs, hfull, h47, h48⟩ := hS
  have hsame := same_nw hA hm hnw
  have hs1 := hs.of_same hsame
  have hr1 := rsp_leaf hArs hA hm hrsp
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hσ : ghKeys.all (fun j ↦ [((49 : Nat), Sym.load 1 56 8), (61, pendS)].lookup j == none) =
      true := by decide
  set g' := gOf [(49, .load 1 56 8), (61, pendS)] (A.envAt k g st.data) with hg'def
  have hg' : Gh r.c r.isXor r.aa r.ab r.ac g' := gh_of (k := k) (A := A) (d := st.data) hσ hg
  have hkeep : ∀ j, j ≠ 49 → j ≠ 61 → g' j = g j := fun j h1 h2 ↦ by
    have e1 : (j == 49) = false := beq_false_of_ne h1
    have e2 : (j == 61) = false := beq_false_of_ne h2
    exact gOf_keep (by simp only [List.lookup, e1, e2])
  have L := segLoads (env := A.envAt k g st.data) hs.held
    ((base_fs (k := k) (B := A) hArs).2.1.trans hg.sa)
  -- The pointer and the slot.
  have hptr : (Sym.load 1 56 8).eval (A.envAt k g st.data) = hc.x.pending.ptr := by
    rw [L.pptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e49 : g' 49 = hc.x.pending.ptr := hptr
  have e61 : g' 61 = hc.x.pending.ptr + BitVec.ofNat 64 (8 * sc.seg.pending.size) :=
    add8_eval (env := A.envAt k g st.data) (base := .load 1 56 8) (v := 48) hptr h48
  -- The slot is in the pending counts' block: there is room.
  have hlt : sc.seg.pending.size < hc.x.pending.cap.toNat := by
    have := L.lt.2.2.2.2.2.2.2.2
    have hne : sc.seg.pending.size ≠ hc.x.pending.cap.toNat := fun he ↦ by
      have := hfull.2 he
      cases this
    omega
  have hcap : hc.x.pending.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  have hb := SegVec.blocks_split .pending hc
  rw [show (SegVec.pending.hdr hc.x).block SegVec.pending.size =
      [(hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat)] by
    simp only [SegVec.hdr, SegVec.size, VecHdr.block, hcap, ↓reduceIte]] at hb
  have hqB : (hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat) ∈ hc.blocks := by rw [hb]; simp
  have Hd := hs1.held
  obtain ⟨-, hmapq, hnwq⟩ := Hd.live _ hqB
  dsimp only at hmapq hnwq
  have hsub : ∀ q, InRange (g' 61) 8 q →
      InRange hc.x.pending.ptr (8 * hc.x.pending.cap.toNat) q := fun q hq ↦
    inRange_of_off hnwq (o := 8 * sc.seg.pending.size) (k := 8) (by omega) (by rw [← e61]; exact hq)
  have hnw8 : NoWrap (g' 61) 8 := by
    unfold NoWrap at hnwq ⊢
    rw [e61, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * sc.seg.pending.size < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hfr : Fresh2 r.m st1.data r.O B g' 3 :=
    fresh_born P hBrs (by rw [hBrs]; rfl) hBborn hg' hs1 hr1 hdf1 (b := g' 61) (n := 8)
      (by simp [Cut.regions, hBrs, rsFS]) (by decide) (List.mem_append_right _ hqB) hsub hnw8
      (fun j hj ↦ by
        rw [e61, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hmapq _ (by omega))
      (fun j hj ↦ out_blocks hs1 ⟨_, hqB, hsub _ (inRange_off0 hj)⟩)
      fun q _ _ h3 h4 _ ↦ absurd h4 (by omega)
  refine next P hA hm hpc hok hcov hAd hBrs hBb hσ hfr ?_
    (hQ g' hkeep ⟨hownS, σc, hc, tbc, hs1, ⟨hfull, (hkeep 47 (by decide) (by decide)).trans h47,
      (hkeep 48 (by decide) (by decide)).trans h48⟩, e49, e61⟩)
  -- The aliases: the slot.
  have hb3 : (B.envAt k g' st1.data).base 3 = g' 61 :=
    Env.base_eq (n := 8) (by rw [regions_gh (k := k) hBrs hg']; rfl)
  have hp : (pendB 48).eval (B.envAt k g' st1.data) = g' 61 := by
    rw [e61]
    exact add8_eval (base := .var 49) e49 ((hkeep 48 (by decide) (by decide)).trans h48)
  intro q hq
  rw [hBal] at hq
  simp only [pendAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> dsimp only <;>
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb3]
  · exact hp
  · rw [eval_mkAdd64, hp]
    exact BitVec.add_zero _

/-- **The machine's own writes in new tables are a step**: `Seg.writeX` whose tables after
(`hc'`, of the same blocks) are not the cut's. -/
theorem Seg.writeH (P : r.Pre) {X X' : SegHdrs → Prop} {sc' : SegMem GPow} {d' : MachineData}
    (hS : r.Seg sc X d) (hr : rspOf d = r.c.R) (hdf : d.df = false) {Y : BitVec 64 → Prop}
    (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem fun p ↦ Y p ∨
      (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p))
    (hown : sc'.seg.own = sc.seg.own) (hg : sc'.mem.g = sc.mem.g)
    (hX : ∀ {σc hc tbc}, SegHeld σc d.dmem r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc →
      FrameOk σc d.dmem r.c.R r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc → X hc →
      ∃ hc' : SegHdrs, hc'.blocks = hc.blocks ∧ emptyCtrls hc' = emptyCtrls hc ∧
        (∀ p, Y p → SegW r.c.sa hc sc.seg r.c.pg r.c.n p) ∧
        SegHeld σc d'.dmem r.c.sa hc' sc' r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc ∧ X' hc') :
    r.Seg sc' X' d' := by
  obtain ⟨hown0, σc, hc, tbc, hs, hXc⟩ := hS
  have O := Seg.on P hs hr hdf
  have F := (Seg.frameOk P hs).1
  have H := O.held
  obtain ⟨hc', hb, he, hXw, hH, hX'⟩ := hX H F hXc
  have hnwP : ∀ i < r.c.n, NoWrap (r.c.pg i) (cellBytes * pageCells) := fun i hi ↦
    H.disj.1 _ (by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inr (.inl (.inl (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩))))))
  have hs2 : SegStep r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
      r.W σc hc' sc' tbc d d' :=
    SegStep.of_writes_hdrs O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 H.live hk hw
      (fun p hp ↦ hp.elim (fun h ↦ .inl (hXw p h)) fun h ↦ .inr (.inr h))
      (fun p hp ho ↦ hp.elim
        (fun h ↦ H.notOwned p (segW_regions (hXw p h) hnwP) ho)
        fun h ↦ F.notOwned p ⟨_, List.mem_singleton_self _, h.1⟩ ho)
      (fun l hl i hi hp ↦ hp.elim
        (fun h ↦ by
          obtain ⟨x, hx, hin⟩ := segW_regions (ga := r.c.ga) (pgt := r.c.pgt) (gh := r.c.gh)
            (t := sc.mem.g) (hXw _ h) hnwP
          exact H.got x hx l hl i hi hin)
        fun h ↦ F.got l hl i hi h.1)
      hb (fun e h ↦ he ▸ h) hH hg
      fun p hp ↦ hp.elim (fun h ↦ H.isSome_of_regions (segW_regions (hXw p h) hnwP))
        fun h ↦ mapped_byte F.mapped h.1
  refine ⟨hown.trans hown0, σc, hc', tbc, (SegStep.trans P.on.rt.2.2.1 P.on.held.live hs hs2 hown0
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [hr, ← P.pre.rsp]; exact h1) h2).mono
    fun p hp ↦ hp.elim id id, hX'⟩

/-- **The overlay cell's count raised, and the push's facts** (`O2` to `G1`/`F1`, `O4` to
`G2`/`F2`): the leaf's writes exactly `wOverCnt o` (the count, at the cell's `24`, region 3; the
old count in the frame at `o`, the ghost `v`), the pending counts full as `full` says. -/
theorem cnt_edge (H : r.Hyp ρ k) {A B : Cut2} {t : SegMem GPow} {c o v : Nat} {full : Bool}
    {Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : r.At k A (r.QO2 t c) g st)
    (hσ : ghKeys.all (fun j ↦ (σpushK v).lookup j == none) = true)
    (hv : (σpushK v).lookup v = some (.load 3 24 4)) (hArs : A.rs = rsFS ++ [(63, 32)])
    (hAd : A.dirty = dirtyRs ++ A.born.map (bornDirty A.rs))
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (hBrs : B.rs = rsFS ++ []) (hBb : B.bounds = bds)
    (hBal : B.aliases = []) (hfit : (t.slot c).1.count + 1 < 2 ^ 32) (ho : o + 8 ≤ 1160)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 (σpushK v) A B 3 S A.dirty = true)
    (hcov : dirtyRs.all (covered (σpushK v) [] A B) = true) (hw : wrOk S (wOverCnt o) = true)
    (hfull : full = true ↔ (Sym.load 1 64 8).eval (A.envAt k g st.data) =
      (Sym.load 1 48 8).eval (A.envAt k g st.data))
    (hQ : ∀ g', (∀ j, (σpushK v).lookup j = none → g' j = g j) → r.QG t c full g' st1.data →
      g' v = BitVec.ofNat 64 (ProverAsm.Model.Segments.segCnt t c) → Q' g' st1.data) :
    r.At k B Q' (gOf (σpushK v) (A.envAt k g st.data)) st1 := by
  have P := H.pre
  obtain ⟨hg, hdf, hoc, hS⟩ := hA.p
  have hr := cut_rsp hArs hArsp hA
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hsame := write_same hm hA.wf hw
  have hb3 : (A.envAt k g st.data).regions[3]? = some (g 63, 32) := by
    rw [regions_gh (k := k) hArs hg]; rfl
  have hnw3 : NoWrap (g 63) 32 := hA.wf.noWrap 3 _ _ hb3
  have e24 : (g 63 + 24#64).toNat = (g 63).toNat + 24 := by
    unfold NoWrap at hnw3
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- The bytes the leaf writes: the count, or a frame word off the rows.
  have hsplit : ∀ p, InLim (A.envAt k g st.data) ((wOverCnt o).map fun w ↦ (w.r, w.off, w.off + w.n)) p →
      InRange (g 63 + 24#64) 4 p ∨
        (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p) := by
    intro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [wOverCnt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ((ProverX64V3Clmul.Runtime.inRange_iff (by rw [e24]; unfold NoWrap at hnw3; omega)).2
        ⟨by rw [e24]; exact h1, by rw [e24]; exact h2⟩)
    · exact .inr (frame_off P hArs hg ho hb h1 h2)
  have hfit' : ((afterOver t c).over c).1.count + 1 < 2 ^ 32 := by
    rw [afterOver_over, over_slot hoc]; exact hfit
  have hownA : (afterOver t c).own c = false := by
    simp only [SegMem.own, (afterOver_fields t c).2.2.1]; exact hoc
  obtain ⟨hCp, hCn, hCo, hCg⟩ := cntOver_fields (afterOver t c) c
  refine next P hA hm hpc hok hcov hAd hBrs hBb hσ (fresh2_none (by rw [hBrs]; decide))
    (no_al hBal) (hQ _ (fun j hj ↦ gOf_keep hj) ⟨hoc, ?_⟩ ?cnt)
  case cnt =>
    obtain ⟨-, -, -, -, -, -, hCell⟩ := hS
    have hld : (Sym.load 3 24 4).eval (A.envAt k g st.data) =
        BitVec.ofNat 64 ((afterOver t c).over c).1.count := load_of (Env.base_eq hb3) hCell.count
    rw [afterOver_over, over_slot hoc] at hld
    rw [gOf, sv, hv]
    exact hld
  refine Seg.writeH P hS hr hdf (Y := InRange (g 63 + 24#64) 4) hk
    (fun p hp ↦ hsame p fun hin ↦ hp (hsplit p hin)) hCo hCg fun {σc hc tbc} Hd F ⟨hOv, hCell⟩ ↦ ?_
  obtain ⟨i, hi, hf, hkey, hx63⟩ := hOv
  obtain ⟨ob, L, oo, hqB, -, hnwq, hoL, hoff⟩ := Hd.overBucket hi hf
  have e32 : bucketAt hc.x.overCtrl i + 32#64 = g 63 + 24#64 := by
    rw [hx63, BitVec.add_assoc]; rfl
  have e63 : g 63 = ob + BitVec.ofNat 64 (oo + 8) := by
    rw [hx63]; exact hoff 8
  -- The count's bytes are the overlay block's.
  have hblk : ∀ p, InRange (g 63 + 24#64) 4 p → InRange ob L p := fun p hp ↦ by
    have h' := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e24]; unfold NoWrap at hnw3; omega)).1 hp
    rw [e24] at h'
    exact inRange_of_off hnwq (o := oo + 8) (k := 32) (by omega) (by
      rw [← e63]; exact inRange_nat (by omega) (by omega))
  have L1 := segLoads (env := A.envAt k g st.data) Hd
    ((base_fs (k := k) (B := A) hArs).2.1.trans hg.sa)
  -- The new count.
  have hld : (Sym.load 3 24 4).eval (A.envAt k g st.data) =
      BitVec.ofNat 64 ((afterOver t c).over c).1.count :=
    load_of (Env.base_eq hb3) hCell.count
  have hcnt := write_word hm hw (w := ⟨3, 24, 4, cnt1 3⟩) (by simp [wOverCnt]) hb3 (by decide)
    (cnt1_eval hld hfit') (by show _ < 4294967296; omega)
  have hH := Hd.countOver hk hownA hi hf hkey (by rw [← hx63]; exact hCell)
    (fun p hfoot hn ↦ hsame p fun hin ↦ (hsplit p hin).elim (fun h ↦ hn (by rw [e32]; exact h))
      fun h ↦ foot_not_frame Hd F hfoot h.1)
    (by rw [e32]; exact hcnt)
  obtain ⟨-, -, -, -, -, -, -, ltnb, ltpl⟩ := L1.lt
  refine ⟨_, SegHdrs.setOver_blocks _ _ _, emptyCtrls_setOver _ _ _,
    fun p hp ↦ .inr (.inl ⟨_, hqB, hblk p hp⟩), hH, ?_, ?_, ?_⟩
  · -- Full: the length is the capacity.
    change (_ ↔ (cntOver (afterOver t c) c).seg.pending.size = hc.x.pending.cap.toNat)
    rw [hfull, L1.plen, L1.pcap, hCp]
    have hcap := (hc.x.pending.cap).isLt
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hcap] at this
    · intro he; show _ = _; rw [he]
  · show nbumpS.eval _ = _
    rw [hCn]; exact nbumpS_eval L1.nbump ltnb
  · show (Sym.load 1 64 8).eval _ = _
    rw [hCp]; exact L1.plen

/-! ## The steps -/

theorem from_O1 (H : r.Hyp ρ k) (hC1v : r.From ρ k C1v r.qC1v) : r.From ρ k O1 r.qO1 := by
  intro g st hA
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wO1 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact hC1v _ _ (over_edge (A := O1) (B := C1v) (t := r.s) (c := r.aa) (v := 56) (u := 44)
    (Q' := r.qC1v) (σ := σown ++ [(63, .var 46), (44, usedS 56)]) H hA rfl rfl rfl rfl
    (List.mem_singleton_self 3) rfl rfl hA.p.1.aa (aa_lt H.pre) hm hpc ok_O1_C1v.1 ok_O1_C1v.2
    (by decide) rfl rfl rfl rfl nw_reads.2.1 rsp_O.1 fun _ _ h ↦ h)

theorem from_O3 (H : r.Hyp ρ k) (hC2v : r.From ρ k C2v r.qC2v) : r.From ρ k O3 r.qO3 := by
  intro g st hA
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wO3 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hQ, hLa⟩ := hA.p.2.2
  have hA' : r.At k O3 (r.QO r.s2 r.ab) g st := { hA with p := ⟨hA.p.1, hA.p.2.1, hQ⟩ }
  have ho : r.s2.seg.own = r.s.seg.own := by unfold RC.s2; exact own_read r.s r.aa
  exact hC2v _ _ (over_edge (A := O3) (B := C2v) (t := r.s2) (c := r.ab) (v := 57) (u := 45)
    (Q' := r.qC2v) (σ := σown ++ [(63, .var 46), (45, usedS 57)]) H hA' rfl rfl rfl
    rfl (List.mem_singleton_self 3) rfl ho hA.p.1.ab (ab_lt H.pre) hm hpc ok_O3_C2v.1
    ok_O3_C2v.2 (by decide) rfl rfl rfl rfl nw_reads.2.2.2.2.1 rsp_O.2.1 fun g' hk h ↦
      ⟨h, laK_keep ⟨hk 25 rfl, hk 26 rfl, hk 27 rfl, hk 64 rfl⟩ hLa⟩)

theorem from_Q1 (H : r.Hyp ρ k) (hO2 : r.From ρ k O2 r.qO2) : r.From ρ k Q1 r.qQ1 := by
  intro g st hA
  obtain ⟨⟨hown, hS⟩, hLa⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wQ1 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov, hrsp, hrdi, hrsi⟩ := ok_Q1_O2
  refine cont hO2 (over_call_fr (A := Q1) (B := O2) (Q' := r.qO2) (v := 12)
    (sc := afterOver r.s r.aa) (c := r.aa) H hA rfl rfl rfl (List.mem_singleton_self 3) rfl rfl
    rfl hm hpc hok hcov hrsp hrdi hrsi hS (afterOver_ranges _ _) (ghost_aa H.pre hA) ?_)
  intro g' d2 _ hk hS'
  have hS2 : r.Seg (afterOver r.s r.aa) (fun h ↦ OverF (afterOver r.s r.aa) r.aa 63 g' h d2) d2 := by
    rw [afterOver_over] at hS'
    exact hS'
  refine ⟨⟨hown, hS2⟩, lanes_keep ⟨hk 25 (by decide), hk 26 (by decide), hk 27 (by decide)⟩ hLa⟩

theorem from_Q2 (H : r.Hyp ρ k) (hO4 : r.From ρ k O4 r.qO4) : r.From ρ k Q2 r.qQ2 := by
  intro g st hA
  obtain ⟨⟨hown, hS⟩, hLa, hLb⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wQ2 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov, hrsp, hrdi, hrsi⟩ := ok_Q2_O4
  refine cont hO4 (over_call_fr (A := Q2) (B := O4) (Q' := r.qO4) (v := 7)
    (sc := afterOver r.s2 r.ab) (c := r.ab) H hA rfl rfl rfl (List.mem_singleton_self 3) rfl rfl
    rfl hm hpc hok hcov hrsp hrdi hrsi hS (s2_ranges.trans (afterOver_ranges _ _)) (ghost_ab H.pre hA) ?_)
  intro g' d2 _ hk hS'
  have hS2 : r.Seg (afterOver r.s2 r.ab) (fun h ↦ OverF (afterOver r.s2 r.ab) r.ab 63 g' h d2) d2 := by
    rw [afterOver_over] at hS'
    exact hS'
  refine ⟨⟨hown, hS2⟩, laK_keep ⟨hk 25 (by decide), hk 26 (by decide),
    hk 27 (by decide), hk 64 (by decide)⟩ hLa,
    lanes_keep ⟨hk 22 (by decide), hk 23 (by decide), hk 24 (by decide)⟩ hLb⟩

theorem from_O2 (H : r.Hyp ρ k) (hG1 : r.From ρ k G1 r.qG1) (hF1 : r.From ρ k F1 r.qF1) :
    r.From ρ k O2 r.qO2 := by
  intro g st hA
  obtain ⟨hQ, hLa⟩ := hA.p.2.2
  have hA' : r.At k O2 (r.QO2 r.s r.aa) g st := { hA with p := ⟨hA.p.1, hA.p.2.1, hQ⟩ }
  have hfit : (r.s.slot r.aa).1.count + 1 < 2 ^ 32 := by
    have := H.pre.pre.fit r.aa; omega
  refine At2.walkE H.ok H.placed hA (H.cut_over hA rfl hA'.p.2.2.2 fun _ h ↦ h.1) wO2 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · exact hG1 _ _ (cnt_edge (B := G1) (full := false) (v := 64) (Q' := r.qG1) H hA' (by decide) rfl rfl rfl rfl rfl rfl rfl
      hfit (by decide) hm hpc ok_O2_G1.1 ok_O2_G1.2 wr_O2 (full_iff hcs.1) fun g' hk h hc ↦
        ⟨h, lanes_keep ⟨hk 25 rfl, hk 26 rfl, hk 27 rfl⟩ hLa, hc⟩)
  · exact hF1 _ _ (cnt_edge (B := F1) (full := true) (v := 64) (Q' := r.qF1) H hA' (by decide) rfl rfl rfl rfl rfl rfl rfl
      hfit (by decide) hm hpc ok_O2_F1.1 ok_O2_F1.2 wr_O2 (full_iff hcs.1) fun g' hk h hc ↦
        ⟨h, lanes_keep ⟨hk 25 rfl, hk 26 rfl, hk 27 rfl⟩ hLa, hc⟩)

theorem from_O4 (H : r.Hyp ρ k) (hG2 : r.From ρ k G2 r.qG2) (hF2 : r.From ρ k F2 r.qF2) :
    r.From ρ k O4 r.qO4 := by
  intro g st hA
  obtain ⟨hQ, hLa, hLb⟩ := hA.p.2.2
  have hA' : r.At k O4 (r.QO2 r.s2 r.ab) g st := { hA with p := ⟨hA.p.1, hA.p.2.1, hQ⟩ }
  have hfit : (r.s2.slot r.ab).1.count + 1 < 2 ^ 32 := by
    have := fit_read (j := 2) H.pre.pre.fit r.aa r.ab
    unfold RC.s2; omega
  refine At2.walkE H.ok H.placed hA (H.cut_over hA rfl hA'.p.2.2.2 fun _ h ↦ h.1) wO4 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · exact hG2 _ _ (cnt_edge (B := G2) (full := false) (v := 65) (Q' := r.qG2) H hA' (by decide) rfl rfl rfl rfl rfl rfl rfl
      hfit (by decide) hm hpc ok_O4_G2.1 ok_O4_G2.2 wr_O4 (full_iff hcs.1) fun g' hk h hc ↦
        ⟨h, laK_keep ⟨hk 25 rfl, hk 26 rfl, hk 27 rfl, hk 64 rfl⟩ hLa,
          lanes_keep ⟨hk 22 rfl, hk 23 rfl, hk 24 rfl⟩ hLb, hc⟩)
  · exact hF2 _ _ (cnt_edge (B := F2) (full := true) (v := 65) (Q' := r.qF2) H hA' (by decide) rfl rfl rfl rfl rfl rfl rfl
      hfit (by decide) hm hpc ok_O4_F2.1 ok_O4_F2.2 wr_O4 (full_iff hcs.1) fun g' hk h hc ↦
        ⟨h, laK_keep ⟨hk 25 rfl, hk 26 rfl, hk 27 rfl, hk 64 rfl⟩ hLa,
          lanes_keep ⟨hk 22 rfl, hk 23 rfl, hk 24 rfl⟩ hLb, hc⟩)

theorem from_G1 (H : r.Hyp ρ k) (hH1 : r.From ρ k H1 r.qH1) : r.From ρ k G1 r.qG1 := by
  intro g st hA
  obtain ⟨⟨hown, hS⟩, hLa⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wG1 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact hH1 _ _ (push_slot H hA hS rfl rfl rfl rfl (List.mem_singleton_self 3) rfl hm hpc
    ok_G1_H1.1 ok_G1_H1.2 nw_reads.2.2.1 rsp_O.2.2.1 fun g' hk hS' ↦
      ⟨⟨hown, hS'⟩, laK_keep ⟨hk 25 (by decide) (by decide), hk 26 (by decide) (by decide),
        hk 27 (by decide) (by decide), hk 64 (by decide) (by decide)⟩ hLa⟩)

theorem from_G2 (H : r.Hyp ρ k) (hH2 : r.From ρ k H2 r.qH2) : r.From ρ k G2 r.qG2 := by
  intro g st hA
  obtain ⟨⟨hown, hS⟩, hLa, hLb⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wG2 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact hH2 _ _ (push_slot H hA hS rfl rfl rfl rfl (List.mem_singleton_self 3) rfl hm hpc
    ok_G2_H2.1 ok_G2_H2.2 nw_reads.2.2.2.2.2 rsp_O.2.2.2.1 fun g' hk hS' ↦
      ⟨⟨hown, hS'⟩, laK_keep ⟨hk 25 (by decide) (by decide), hk 26 (by decide) (by decide),
        hk 27 (by decide) (by decide), hk 64 (by decide) (by decide)⟩ hLa, lbK_keep ⟨hk 22 (by decide) (by decide),
        hk 23 (by decide) (by decide), hk 24 (by decide) (by decide), hk 65 (by decide) (by decide)⟩ hLb⟩)

end RC

end

#guard_axioms RC.seg_call_fr
#guard_axioms RC.over_call_fr
#guard_axioms RC.from_O1
#guard_axioms RC.from_O2
#guard_axioms RC.from_O3
#guard_axioms RC.from_O4
#guard_axioms RC.from_Q1
#guard_axioms RC.from_Q2
#guard_axioms RC.from_G1
#guard_axioms RC.from_G2

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
