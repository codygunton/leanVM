module

public import ProverAsm.Layout.FillJob.Keccak.BlockFacts
public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public import ProverAsm.Layout.FillJob.Block.ClmulLeaf
public import ProverAsm.Layout.FillJob.Block.Tables
public import ProverAsm.Keccak.X64.ScalarIn
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import ProverAsm.Runtime.X64.CallRule

/-!
# `KECCAK`'s block closure: what its steps share

`FactOk fact`, a fact table that is `preFact` before the rows. What the steps share, on the fills' shared layer
(`Block.Cut`), each step within the block's `Rd` and `Wr` (`Blk.tr`):

- `walkK`: a cut's walk;
- `common_leaf`: `Common` after a leaf that writes only the frame, off the live slots; `common_call`: after a callee
  that writes only its stack and such frame bytes;
- `got_load`: a GOT slot's word, the function's address, at every cut (`GotAt`);
- `memset_call`, `memcpy_call`, `keccakF_call`: the piece's calls.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff keep regs FrameAt GotAt)

@[expose] public section

/-- A fact table that is `preFact` before the rows (`preCuts`, `cK`, `cKr`). -/
def FactOk [Kraken.Labels] (fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ J n, n < 102 → fact J n = preFact J n

/-- The ghosts an edge keeps: ghost 17 (the frame's base) and the start's (`keepG`). -/
def keepOk (σ : List (Nat × Sym)) : Bool := svKeep σ (17 :: keepG)

/-- An edge's ghost of `l` is the ghost before. -/
theorem gOf_svKeep [Kraken.Labels] {σ : List (Nat × Sym)} {l : List Nat} (h : svKeep σ l = true) {env : Env} {x : Nat}
    (hx : x ∈ l) : gOf σ env x = env.vars x :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h x hx))

/-- A leaf's writes within `[lo, hi)` of region `r` are within any wider range of it. -/
theorem writesWithin_widen {S : SState} {r lo hi lo' hi' : Nat} (h : writesWithin S [(r, lo, hi)] = true)
    (hl : lo' ≤ lo) (hh : hi ≤ hi') : writesWithin S [(r, lo', hi')] = true := by
  simp only [writesWithin, List.all_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h ⊢
  exact fun w hw => ⟨⟨(h w hw).1.1, by have := (h w hw).1.2; omega⟩, by have := (h w hw).2; omega⟩

/-- A leaf that writes nothing. -/
theorem writesWithin_nil {S : SState} (h : S.mem = []) (l : List (Nat × Nat × Nat)) : writesWithin S l = true := by
  simp [writesWithin, h]

/-- **The start's guard**, `RCX ≤ R15` (unsigned). -/
theorem c0Cond_eval [Kraken.Labels] {E : Env} {a b : Nat} (ha : (E.vars 101).toNat = a) (hb : (E.vars 115).toNat = b) :
    (SBool.or (.cmp .ult .W64 (.var 101) (.var 115)) (.cmp .eq .W64 (.var 101) (.var 115))).eval E = decide (a ≤ b) :=
        by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, BitVec.ult, ha, hb]
  rcases Nat.lt_or_ge a b with h | h
  · simp [h, Nat.le_of_lt h]
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · have e : E.vars 101 = E.vars 115 := BitVec.eq_of_toNat_eq (by rw [ha, hb, h'])
      simp [e, h']
    · have e : E.vars 101 ≠ E.vars 115 := fun e => by rw [e, hb] at ha; omega
      simp [e, Nat.not_lt.mpr h, Nat.not_le.mpr h']

/-- **The block's rows** as the start computes them: `min (RCX - R15) R14`, `R15 < RCX`. -/
theorem nS_eval [Kraken.Labels] {E : Env} {a b c : Nat} (ha : (E.vars 101).toNat = a) (hb : (E.vars 115).toNat = b)
    (hc : (E.vars 114).toNat = c) (hba : b < a) : nS.eval E = BitVec.ofNat 64 (min (a - b) c) := by
  have hle : E.vars 115 ≤ E.vars 101 := by rw [BitVec.le_def, ha, hb]; exact Nat.le_of_lt hba
  have hs : (E.vars 101 - E.vars 115).toNat = a - b := by rw [BitVec.toNat_sub_of_le hle, ha, hb]
  have hlt : min (a - b) c < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (hc ▸ (E.vars 114).isLt)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [nS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, hs, hc]
  split
  · rename_i h
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
    rw [hc]
    omega
  · rename_i h
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Decidable.not_not] at h
    rw [hs]
    omega

/-- A 64-bit value is the `BitVec.ofNat` of its `toNat`. -/
theorem eq_ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A byte in `[o, o + n)` of a range from `rsp + o` (no wrap): the address is `rsp + (o + i)`. -/
theorem add_off (b : BitVec 64) (o i : Nat) : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) :=
    by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A byte of `[lo, hi)` of region 0, `hi` within the frame region, is a byte of `dirtyAll`. -/
theorem inLim_dirty0 [Kraken.Labels] {E : Env} {l : List (Nat × Nat × Nat)} {lo hi : Nat} (hhi : hi ≤ frameSize + 8)
    {a : BitVec 64} (h : InLim E (l ++ dirtyAll ++ [(0, lo, hi)]) a) (hl : ∀ q ∈ l, q ∈ dirtyAll) :
        InLim E dirtyAll a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with (hq | hq) | rfl
  · exact ⟨q, hl q hq, b, sz, hb, h1, h2⟩
  · exact ⟨q, hq, b, sz, hb, h1, h2⟩
  · refine ⟨(0, 0, frameSize + 8), List.mem_cons_self .., b, sz, hb, by simp only; omega, by simp only at h2 ⊢; omega⟩

section
variable [Host] {k : Nat} {J : Job}

theorem Start.frame_noWrap (hJ : Start J) : NoWrap (Fragment.fragBase J.m0) (frameSize + 8) :=
  Block.frame_noWrap hJ.pre.2.2.2.2.1 hJ.s8 hJ.pre.2.2.2.2.2.2.2.2.1

omit [Host] in
/-- A cut of `KECCAK`'s shape. -/
abbrev KCut (c : Cut2) : Prop := shape.IsCut c = true

omit [Host] in
theorem KCut.r0 {c : Cut2} (hc : KCut c) : c.rs[0]? = some (17, frameSize + 8) := isCut_rs hc (by decide)

omit [Host] in
/-- A cut with a cut's regions, dirty ranges and labels has its shape. -/
theorem KCut.of {c c' : Cut2} (h : KCut c') (h1 : c.rs = c'.rs) (h2 : c.ro = c'.ro) (h3 : c.born = c'.born)
    (h4 : c.dirty = c'.dirty) (h5 : c.labels = c'.labels) : KCut c := by
  simpa only [KCut, Shape.IsCut, onlyFrame, h1, h2, h3, h4, h5] using h

omit [Host] in
theorem kc0 : KCut cE := by decide +kernel
omit [Host] in
theorem kcL0 : KCut (cL 0) := by decide +kernel
omit [Host] in
theorem kc_c0 : KCut { c0 with dirty := dirtyAll } := by decide +kernel

omit [Host] in
/-- Every cut before the rows but the start has `KECCAK`'s shape. -/
theorem kcL (j : Nat) : KCut (cL j) := kcL0.of rfl rfl rfl rfl rfl

/-- A cut before the rows has `KECCAK`'s shape. -/
macro "kc" : tactic => `(tactic| first | exact kc0.of rfl rfl rfl rfl rfl | exact kcL _)

/-- **A cut's walk**, its steps the block's. -/
theorem walkK (hp : Placed code k) (hJ : Start J) {c : Cut2} (hc : KCut c)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c P g st) {lv : List Leaf} (hw : run code jt cuts c.i c.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (c.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (c.envAt k g st.data) k st' → Eventually (J.tr shape) R st') lv) :
    Eventually (J.tr shape) R st :=
  At2.walkR (J.lift shape) hp hA (cut_in hJ.pre hJ.s8 hc hA) hw hret cont

/-- **An edge keeps the start's ghosts.** -/
theorem gOf_keep {σ : List (Nat × Sym)} (h : keepOk σ = true) {c : Cut2} {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {x : Nat} (hx : x ∈ 17 :: keepG) :
    gOf σ (c.envAt kk g d) x = g x :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h x hx))

/-- **`Common` after a leaf** in the frame that leaves the live slots, the ghosts `keepG` kept. -/
theorem common_leaf (hJ : Start J) {A : Cut2} (hcA : KCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) (hc : Common J g st.data)
    {Sy : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) Sy d) {b : Bool}
    (hw : shape.frameOk b Sy = true) {g' : Nat → BitVec 64} (hg : ∀ x ∈ keepG, g' x = g x) : Common J g' d :=
  .of (com_leaf hJ.pre hcA hA hc.com hm hw) fun x hx => (hg x hx).trans (hc.2.2 x hx)

/-- **`Common` after a call** entered at the frame's base with `Sc + 8 ≤ S` bytes of stack, writing only its stack
and frame bytes off the live slots, keeping the direction flag, the ghosts `keepG` kept. -/
theorem common_call (hJ : Start J) {Sc : Nat} (hSc : Sc + 8 ≤ J.S) {d1 d2 : MachineData}
    (hrsp1 : rspOf d1 = Fragment.fragBase J.m0) {g : Nat → BitVec 64} (hC : Common J g d1)
    {W : BitVec 64 → Prop} (hW : ∀ p, W p → InFrameB J.m0 frameSize p)
    (hWk : ∀ o ∈ keep, ∀ i < o.2, ¬ W (rspOf J.m0 + BitVec.ofNat 64 (o.1 + i)))
    (hso : SameOutside d1.dmem d2.dmem (fun p => W p ∨ scratch d1 Sc p)) (hdf : d2.df = d1.df)
    {g' : Nat → BitVec 64} (hg : ∀ x ∈ keepG, g' x = g x) : Common J g' d2 := by
  obtain ⟨⟨hmem, hkeep⟩, hdf1, hkg⟩ := hC
  have hsc := fun q h => scratch_below hrsp1 hSc hJ.pre.2.2.2.2.1.1 hJ.pre.2.2.2.2.2.2.2.2.1 (p := q) h
  refine ⟨⟨fun p hp => (hso p fun h => hp (h.elim (fun h => .inr (hW p h)) fun h => .inl (hsc p h).1)).trans
      (hmem p hp),
    fun o ho i hi => (hso _ fun h => ?_).trans (hkeep o ho i hi)⟩, hdf.trans hdf1, fun x hx => (hg x hx).trans
        (hkg x hx)⟩
  refine h.elim (hWk o ho i hi) fun h => (hsc _ h).2 ?_
  have hle : o.1 + o.2 ≤ frameSize := shape.keep_le o ho
  have h8 := hJ.pre.2.2.2.2.1.1
  have := hJ.s8
  have e : rspOf J.m0 + BitVec.ofNat 64 (o.1 + i) = Fragment.fragBase J.m0 + BitVec.ofNat 64 (o.1 + i + 8) := by
    rw [Fragment.fragBase_add J.m0 (by omega), show o.1 + i + 8 - 8 = o.1 + i by omega]
  rw [e]
  exact inRange_off _ (show o.1 + i + 8 < frameSize + 8 by omega)

/-- **A GOT slot's word** (`memset`'s or `memcpy`'s, region `r`, base ghost `v`) is the function's address at every
cut
of the shape. -/
theorem got_load (hJ : Start J) {c : Cut2} (hc : KCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {r v : Nat} {l : Label}
    (hl : l ∈ ["memset", "memcpy"]) (hr : c.rs[r]? = some (v, 8)) (hv : g v = gotAddr l) :
    Int64.ofBitVec ((c.envAt k g st.data).load r 0 8) = Kraken.Labels.label! l := by
  have hb : (c.envAt k g st.data).regions[r]? = some (gotAddr l, 8) := by
    show (c.regions g)[r]? = _
    rw [Cut.regions_get, hr, Option.map_some, hv]
  have hw := (hJ.got.1 l hl).1
  have hx : (c.envAt k g st.data).load r 0 8 = (Kraken.Labels.label! l).toBitVec := by
    refine ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun i hi => ?_
    have hcg : CallGot (gotAddr l + BitVec.ofNat 64 i) :=
      ⟨l, (by decide : ∀ l ∈ ["memset", "memcpy"], l ∈ ["memcpy", "memmove", "memset", "bcmp"]) l hl, inRange_off _ hi⟩
    have hns : ∀ q, q = gotAddr l + BitVec.ofNat 64 i → ¬ BlockStk J.S frameSize J.m0 q := fun q e h =>
      hJ.got.2 q h (e ▸ hcg)
    rw [Env.base_eq hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    show st.data.dmem.get? _ = _
    rw [hA.frame _ fun h => ?_]
    · have := ProverAsm.Runtime.WordAt.byte hw hi
      rwa [← ProverAsm.Witness.X64.Tramp.Run.byteOf_eq] at this
    · rcases h with h | h | h | h
      · rw [isCut_dirty hc] at h
        exact hns _ rfl ((inFrameB_cases hJ.s8 hJ.pre.2.2.2.2.1 hJ.pre.2.2.2.2.2.2.2.2.1
          (inLim_frame hc hA h)).imp_left scratchRet_of_scratch)
      · exact h
      · exact h.2.2.2 ⟨hcg, fun hs => hns _ rfl (.inl (scratchRet_of_scratch hs))⟩
      · have := hw.1 i hi
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  rw [hx]
  rfl

/-- **A byte of `dirtyAll` under `A`'s regions is one under `B`'s**, region 0 the same. -/
theorem inLim_keep {A B : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hB0 : B.rs[0]? = some (17, frameSize + 8)) {kk kk' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h17 : g' 17 = g 17) {a : BitVec 64} (h : InLim (A.envAt kk g d) dirtyAll a) :
    InLim (B.envAt kk' g' d') dirtyAll a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  refine ⟨q, hq, b, sz, ?_, h1, h2⟩
  obtain rfl := List.mem_singleton.mp hq
  show (B.regions g')[0]? = _
  rw [Cut.regions_get, hB0, Option.map_some, h17]
  rw [show (A.envAt kk g d).regions[0]? = (A.regions g)[0]? from rfl, Cut.regions_get, hA0, Option.map_some] at hb
  exact hb

/-- **A call of `memset`, one step** of the block, its stack and destination the block's. -/
theorem memset_specR {Sm : Nat} (hb : J.rt.budget ≤ Sm) :
    SpecR (J.tr shape) (Kraken.Labels.label! "memset")
      (fun m => (MemsetPre m ∧ StackOk m Sm ∧ CallRule m) ∧ (∀ q, scratchRet m Sm q → J.Rd shape q) ∧
        ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m Sm q → J.Wr shape q)
      (fun m m' => ProverAsm.Runtime.UpToScratch Sm MemsetPost m m' ∧ m'.df = false) :=
  fun _ ⟨⟨h1, h2, h3⟩, h4, h5⟩ =>
    .step _ _ (.inr (.inr (.inr (.inl ⟨Sm, hb, rfl, h1, h2, .loose h3, h4, h5, fun _ h => h⟩)))) fun _ h => .done _ h

/-- **A call of `memcpy`, one step** of the block, its stack, source and destination the block's. -/
theorem memcpy_specR {Sm : Nat} (hb : J.rt.budget ≤ Sm) :
    SpecR (J.tr shape) (Kraken.Labels.label! "memcpy")
      (fun m => (MemcpyPre m ∧ StackOk m Sm ∧ CallRule m) ∧
        (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m Sm q → J.Rd shape q) ∧
        ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m Sm q → J.Wr shape q)
      (fun m m' => ProverAsm.Runtime.UpToScratch Sm MemcpyPost m m' ∧ m'.df = false) :=
  fun _ ⟨⟨h1, h2, h3⟩, h4, h5⟩ =>
    .step _ _ (.inr (.inl ⟨Sm, hb, rfl, h1, h2, .loose h3, h4, h5, fun _ h => h⟩)) fun _ h => .done _ h

/-- **A frame range off the live slots** holds none of their bytes. -/
theorem keep_off {J : Job} (hJ : Start J) {o n : Nat} (hn : o + n ≤ frameSize)
    (h : ∀ p ∈ keep, p.1 + p.2 ≤ o ∨ o + n ≤ p.1) :
    ∀ p ∈ keep, ∀ i < p.2, ¬ InRange (rspOf J.m0 + BitVec.ofNat 64 o) n (rspOf J.m0 + BitVec.ofNat 64 (p.1 + i)) := by
  intro p hp i hi hin
  have hb : p.1 + p.2 ≤ frameSize := shape.keep_le p hp
  have hnw : NoWrap (rspOf J.m0) frameSize := hJ.pre.2.2.2.2.2.2.2.2.1
  unfold NoWrap at hnw
  have h1 := h p hp
  have t : ∀ a < frameSize, (rspOf J.m0 + BitVec.ofNat 64 a).toNat = (rspOf J.m0).toNat + a := fun a ha =>
    Sym.toNat_add_ofNat _ _ (by omega)
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hin
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [t o (by omega)]; omega), t o (by omega), t _ (by omega)] at hin
  omega

omit [Host] in
/-- A leaf that writes nothing is in the frame, off the live slots and the buffer. -/
theorem frameOk_nil {S : SState} (h : S.mem = []) : shape.frameOk true S = true := by
  simp [Shape.frameOk, writesWithin, ProverAsm.Bus.X64.LayoutTables.untouched, findWrite, h]

/-- A frame range from RSP is the block's stack. -/
theorem frame_stk {o n : Nat} (hon : o + n ≤ frameSize) {q : BitVec 64}
    (h : InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q) : J.Rd shape q ∧ J.Wr shape q := by
  have hw : J.Wr shape q := .inr (by
    obtain ⟨i, hi, rfl⟩ : ∃ i < n, q = rspOf J.m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i :=
      ⟨_, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off _ (show o + i < frameSize by omega))
  exact ⟨.inr hw, hw⟩

/-- The frame's byte at offset `o < frameSize` from RSP. -/
theorem frame_off_toNat (hJ : Start J) {o : Nat} (ho : o < frameSize) :
    (rspOf J.m0 + BitVec.ofNat 64 o).toNat = (rspOf J.m0).toNat + o := by
  have hpre := hJ.pre
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.1
  unfold NoWrap at hnw
  exact Sym.toNat_add_ofNat _ _ (by simp only [frameSize] at hnw ho ⊢; omega)

omit [Host] in
/-- `fragBase + (o + 8)` is `rsp + o`. -/
theorem frag_off (m : MachineData) (o : Nat) :
    Fragment.fragBase m + BitVec.ofNat 64 (o + 8) = rspOf m + BitVec.ofNat 64 o := by
  unfold Fragment.fragBase
  rw [show o + 8 = 8 + o by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- A byte of the frame from RSP is no byte of a callee's stack entered at the frame's base. -/
theorem frame_not_scratch (hJ : Start J) {Sc : Nat} (hSc : Sc + 8 ≤ J.S) {d1 : MachineData}
    (hrsp1 : rspOf d1 = Fragment.fragBase J.m0) {o : Nat} (ho : o < frameSize) :
    ¬ scratch d1 Sc (rspOf J.m0 + BitVec.ofNat 64 o) := fun h => by
  have hpre := hJ.pre
  have hS := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.1
  refine (scratch_below hrsp1 hSc hS.1 hnw h).2 ?_
  have hfnw := hJ.frame_noWrap
  unfold NoWrap at hfnw
  unfold InFrameB
  rw [ProverX64V3Clmul.Runtime.inRange_iff hfnw, frame_off_toNat hJ ho,
    Fragment.fragBase_toNat (by have := hS.1; have := hJ.s8; omega)]
  have := hS.1
  have := hJ.s8
  omega

/-- **A call of `memset` through its GOT slot** (region 4, base ghost 21) from cut `A` (region 0 the frame) to the cut
`B` after it, with `Sm + 8 ≤ S` bytes of stack: the `n` bytes from `rsp + o` zero, the rest of memory as at the call
but
for `memset`'s stack, given what `B` asks of that. -/
theorem memset_call {Sm : Nat} (hms : J.rt.budget ≤ Sm) (hSm : Sm + 8 ≤ J.S) (hJ : Start J) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hcA : KCut A) (hA : At2 k J.m0 8 J.Out H0 A P g st) (h5 : A.rs[4]? = some (21, 8))
    (h22 : g 21 = gotAddr "memset")
    (hdf : st.data.df = false) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.callAt (.load 4 0 8) B.i)) {o n : Nat}
    (hrdi : S.reg .rdi = some (.ptr 0 ((o + 8 : Nat) : Int))) (hrsi : S.reg .rsi = some (.lit 0))
    (hrdx : S.reg .rdx = some (.lit n)) (hrsp : S.reg .rsp = some (.ptr 0 0)) (hn : 0 < n)
    (hon : o + n ≤ frameSize) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat}
    (hok : callOk2 σ res [] A B p S dirtyAll [(0, o + 8, o + 8 + n)] [] = true) (hp : B.rs.length ≤ p)
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ dirtyAll ++ [(0, o + 8, o + 8 + n)]) a →
      InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) B.dirty a)
    (hal : ∀ (d : MachineData), ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ (d : MachineData), ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Kept st1.data.dmem st2.data.dmem → st2.data.df = false →
      BytesAt st2.data.dmem (rspOf J.m0 + BitVec.ofNat 64 o) (List.replicate n 0) →
      SameOutside st1.data.dmem st2.data.dmem
        (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q ∨ scratch st1.data Sm q) →
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (J.tr shape) (fun st2 ↦
      At2 k J.m0 8 J.Out H0 B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hpre := hJ.pre
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.1
  have hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.1
  have hr0 := Fragment.region0 hA hcA.r0 st.data
  have hE0 : (A.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hstk.1; have := hJ.s8; omega
  have hfb := Fragment.fragBase_toNat h8
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hE0]
    exact BitVec.add_zero _
  have hk1 : Kept J.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdi : reg st1.data .rdi = rspOf J.m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
    rw [hE0, BitVec.ofInt_natCast, frag_off]
  have hn64 : n < 2 ^ 64 := by simp only [frameSize] at hon; omega
  have hdx : (reg st1.data .rdx).toNat = n := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    rfl
  have hdN := frame_off_toNat hJ (o := o) (by omega)
  -- the bytes `memset` writes, from `rsp + o`
  have hin : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q →
      (rspOf J.m0).toNat + o ≤ q.toNat ∧ q.toNat < (rspOf J.m0).toNat + o + n := fun q h => by
    unfold NoWrap at hnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hdN]; simp only [frameSize] at hnw hon; omega), hdN] at h
    exact h
  have hPc : MemsetPre st1.data ∧ StackOk st1.data Sm ∧ ProverAsm.Runtime.CallRule st1.data := by
    refine ⟨⟨stackOk_below hstk (by omega) hrsp1 hk1, ?_, ?_, ?_⟩, stackOk_below hstk hSm hrsp1 hk1,
      .of (by rw [hrsp1, hfb]; have := hpre.2.2.2.2.2.2.2.2.2; omega) (hm.df.trans hdf)⟩
    · show Mapped _ (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx]
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk1 _ (hmap (o + i) (by omega))
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx]
      unfold NoWrap at hnw ⊢
      rw [hdN]
      simp only [frameSize] at hnw hon ⊢
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hdi, hdx, hrsp1]
      unfold Apart
      rw [hdN, hfb]
      omega
  have ht := got_load hJ hcA hA (l := "memset") (by decide) h5 h22
  refine At2.callR hA hm ⟨hpc.1.trans ht, hpc.2⟩ (memset_specR hms)
    ⟨hPc, fun q h => stack_in hpre hrsp1 hSm q h |>.1, fun q h => h.elim (fun h => (frame_stk hon
        (by rwa [hdi, hdx] at h)).2)
      fun h => (stack_in hpre hrsp1 hSm q (scratchRet_of_scratch h)).2⟩ rfl hok
          (Rc := scratch st1.data Sm) fun st2 hq => ?_
  obtain ⟨⟨⟨dm, ⟨-, hbytes, hso, hsaved⟩, hscr⟩, hkept⟩, hdf2⟩ := hq
  have hnsc : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q → ¬ scratch st1.data Sm q := fun q h hs => by
    obtain ⟨h1, h2⟩ := hin q h
    have hq : q = rspOf J.m0 + BitVec.ofNat 64 (q.toNat - (rspOf J.m0).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [Sym.toNat_add_ofNat _ _ (by have := q.isLt; omega)]
      omega
    rw [hq] at hs
    exact frame_not_scratch hJ hSm hrsp1 (o := q.toNat - (rspOf J.m0).toNat) (by omega) hs
  have hso2 : SameOutside st1.data.dmem st2.data.dmem
      (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q ∨ scratch st1.data Sm q) := fun q h => by
    rw [hscr q fun h' => h (.inr h'), hso q fun h' => h (.inl (by rwa [hdi, hdx] at h'))]
  refine ⟨⟨hso2.mono fun q h => ?_, fun a h => .inl (scratch_outB hpre hrsp1 hSm h),
      fun r b n' hr j hj h => ?_, hkept, hsaved.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, hal st2.data, hbd st2.data,
    fun a h => .inl (hcov st2.data a (h.resolve_right id)), ?_⟩
  · rcases h with h | h
    · refine .inl ⟨(0, o + 8, o + 8 + n), List.mem_singleton_self _, _, _, hr0, ?_⟩
      obtain ⟨h1, h2⟩ := hin q h
      simp only
      rw [hfb]
      omega
    · exact .inr (.inl h)
  · refine hA.outer r b n' hr (by rw [isCut_born hcA]; exact List.not_mem_nil) j hj ?_
    exact scratch_outB hpre hrsp1 hSm h
  · refine hP st2 hkept hdf2 (fun i hi => ?_) hso2
    simp only [List.length_replicate] at hi
    have hb := hbytes i (by simp only [List.length_replicate, hdx]; exact hi)
    simp only [List.getElem_replicate, hsi, hdi] at hb
    simp only [List.getElem_replicate]
    rw [hscr _ (hnsc _ ?_)]
    · exact hb
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := inRange_off (rspOf J.m0 + BitVec.ofNat 64 o) hi
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

/-- **A call of `memcpy` through its GOT slot** (region 6, base ghost 23) from cut `A` (region 0 the frame) to the cut
`B` after it, with `Sm + 8 ≤ S` bytes of stack: the `n` bytes from `rsp + o` those from `rsp + os` (apart), the rest
of memory as at the call but for `memcpy`'s stack, given what `B` asks of that. The ghosts `resM` take words after it.
-/
theorem memcpy_call {Sm : Nat} (hmc : J.rt.budget ≤ Sm) (hSm : Sm + 8 ≤ J.S) (hJ : Start J) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hcA : KCut A) (hA : At2 k J.m0 8 J.Out H0 A P g st) (h6 : A.rs[6]? = some (23, 8))
    (h23 : g 23 = gotAddr "memcpy")
    (hdf : st.data.df = false) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.callAt (.load 6 0 8) B.i)) {o os n : Nat}
    (hrdi : S.reg .rdi = some (.ptr 0 ((o + 8 : Nat) : Int))) (hrsi : S.reg .rsi = some (.ptr 0 ((os + 8 : Nat) : Int)))
    (hrdx : S.reg .rdx = some (.lit n)) (hrsp : S.reg .rsp = some (.ptr 0 0)) (hn : 0 < n)
    (hon : o + n ≤ frameSize) (hosn : os + n ≤ frameSize) (hap : os + n ≤ o ∨ o + n ≤ os)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {p : Nat}
    (hok : callOk2 σ res resM A B p S dirtyAll [(0, o + 8, o + 8 + n)] [] = true) (hp : B.rs.length ≤ p)
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ dirtyAll ++ [(0, o + 8, o + 8 + n)]) a →
      InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) d) d) B.dirty a)
    (hal : ∀ (d : MachineData), ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) d) d) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) d) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ (d : MachineData), ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) d) d)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Kept st1.data.dmem st2.data.dmem → st2.data.df = false →
      (∀ i < n, st2.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (o + i)) =
        st1.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (os + i))) →
      SameOutside st1.data.dmem st2.data.dmem
        (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q ∨ scratch st1.data Sm q) →
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (J.tr shape) (fun st2 ↦
      At2 k J.m0 8 J.Out H0 B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hpre := hJ.pre
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.1
  have hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.1
  have hr0 := Fragment.region0 hA hcA.r0 st.data
  have hE0 : (A.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hstk.1; have := hJ.s8; omega
  have hfb := Fragment.fragBase_toNat h8
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hE0]
    exact BitVec.add_zero _
  have hk1 : Kept J.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdi : reg st1.data .rdi = rspOf J.m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
    rw [hE0, BitVec.ofInt_natCast, frag_off]
  have hsi : reg st1.data .rsi = rspOf J.m0 + BitVec.ofNat 64 os := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((os + 8 : Nat) : Int) = _
    rw [hE0, BitVec.ofInt_natCast, frag_off]
  have hn64 : n < 2 ^ 64 := by simp only [frameSize] at hon; omega
  have hdx : (reg st1.data .rdx).toNat = n := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hdN := frame_off_toNat hJ (o := o) (by omega)
  have hsN := frame_off_toNat hJ (o := os) (by omega)
  have hin : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q →
      (rspOf J.m0).toNat + o ≤ q.toNat ∧ q.toNat < (rspOf J.m0).toNat + o + n := fun q h => by
    unfold NoWrap at hnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hdN]; simp only [frameSize] at hnw hon; omega), hdN] at h
    exact h
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ ProverAsm.Runtime.CallRule st1.data := by
    refine ⟨⟨stackOk_below hstk (by omega) hrsp1 hk1, ?_, ?_, ?_, ?_, ?_, ?_⟩, stackOk_below hstk hSm hrsp1 hk1,
      .of (by rw [hrsp1, hfb]; have := hpre.2.2.2.2.2.2.2.2.2; omega) (hm.df.trans hdf)⟩
    · show Mapped _ (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx]
      intro i hi
      rw [add_off]
      exact hk1 _ (hmap (o + i) (by omega))
    · show Mapped _ (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hsi, hdx]
      intro i hi
      rw [add_off]
      exact hk1 _ (hmap (os + i) (by omega))
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hdx]
      unfold NoWrap at hnw ⊢
      rw [hdN]
      simp only [frameSize] at hnw hon ⊢
      omega
    · show NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hsi, hdx]
      unfold NoWrap at hnw ⊢
      rw [hsN]
      simp only [frameSize] at hnw hosn ⊢
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hdi, hsi, hdx]
      unfold Apart
      rw [hdN, hsN]
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hdi, hdx, hrsp1]
      unfold Apart
      rw [hdN, hfb]
      omega
  have ht := got_load hJ hcA hA (l := "memcpy") (by decide) h6 h23
  refine At2.callR hA hm ⟨hpc.1.trans ht, hpc.2⟩ (memcpy_specR hmc)
    ⟨hPc, fun q h => h.elim (fun h => (frame_stk hosn (by rwa [hsi, hdx] at h)).1) fun h =>
        (stack_in hpre hrsp1 hSm q h).1,
      fun q h => h.elim (fun h => (frame_stk hon (by rwa [hdi, hdx] at h)).2)
        fun h => (stack_in hpre hrsp1 hSm q (scratchRet_of_scratch h)).2⟩ rfl hok
            (Rc := scratch st1.data Sm) fun st2 hq => ?_
  obtain ⟨⟨⟨dm, ⟨-, hbytes, hso, hsaved⟩, hscr⟩, hkept⟩, hdf2⟩ := hq
  have hnsc : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q → ¬ scratch st1.data Sm q := fun q h hs => by
    obtain ⟨h1, h2⟩ := hin q h
    have hq : q = rspOf J.m0 + BitVec.ofNat 64 (q.toNat - (rspOf J.m0).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [Sym.toNat_add_ofNat _ _ (by have := q.isLt; omega)]
      omega
    rw [hq] at hs
    exact frame_not_scratch hJ hSm hrsp1 (o := q.toNat - (rspOf J.m0).toNat) (by omega) hs
  have hso2 : SameOutside st1.data.dmem st2.data.dmem
      (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) n q ∨ scratch st1.data Sm q) := fun q h => by
    rw [hscr q fun h' => h (.inr h'), hso q fun h' => h (.inl (by rwa [hdi, hdx] at h'))]
  refine ⟨⟨hso2.mono fun q h => ?_, fun a h => .inl (scratch_outB hpre hrsp1 hSm h),
      fun r b n' hr j hj h => ?_, hkept, hsaved.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, hal st2.data, hbd st2.data,
    fun a h => .inl (hcov st2.data a (h.resolve_right id)), ?_⟩
  · rcases h with h | h
    · refine .inl ⟨(0, o + 8, o + 8 + n), List.mem_singleton_self _, _, _, hr0, ?_⟩
      obtain ⟨h1, h2⟩ := hin q h
      simp only
      rw [hfb]
      omega
    · exact .inr (.inl h)
  · refine hA.outer r b n' hr (by rw [isCut_born hcA]; exact List.not_mem_nil) j hj ?_
    exact scratch_outB hpre hrsp1 hSm h
  · refine hP st2 hkept hdf2 (fun i hi => ?_) hso2
    have hb := hbytes i (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range, hdx]; exact hi)
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hdi, hsi, hdx] at hb
    have hq : InRange (rspOf J.m0 + BitVec.ofNat 64 o) n (rspOf J.m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      inRange_off _ hi
    rw [← add_off, hscr _ (hnsc _ hq), hb, add_off]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hk1 _ (hmap (os + i) (by omega)))
    rw [hv]
    rfl

/-- **A byte of a read-only table** of the fills' (`tableFillTables`, `keccakFTables`, …) is one the claims read. -/
theorem table_reads {t : Label × List UInt8}
    (ht : t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++ ProverAsm.Statement.Build.X64.unwrittenCellTables ++
      ProverAsm.Statement.Keccak.keccakFTables) {i : Nat} (hi : i < t.2.length) :
    FillReads .keccak J.y J.a ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
  .inl ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)), inRange_off _ hi⟩

/-- `keccak_f`'s contract for the block's steps: its stack, the state and the round constants the block's. -/
theorem keccakF_specR (h : ProverAsm.Keccak.X64.Scalar.KeccakFSpecIn) :
    SpecR (J.tr shape) (Kraken.label! ProverAsm.Statement.Keccak.keccakFSym)
      (fun m => ProverAsm.Statement.Keccak.KeccakFPre m ∧
        (∀ q, ProverAsm.Keccak.X64.Scalar.keccakFRd m q → J.Rd shape q) ∧
        ∀ q, ProverAsm.Keccak.X64.Scalar.keccakFWr m q → J.Wr shape q)
      ProverAsm.Statement.Keccak.KeccakFPost :=
  fun m ⟨hp, hR, hW⟩ => (h m hp).of_imp fun _ _ hs => runStepIn_mono hR hW (.inl hs)

/-- **A call of `keccak_f`** from cut `A` (region 0 the frame) to the cut `B` after it, with `keccakFStack + 8 ≤ S`
bytes of stack, on the 200 bytes from `rsp + o` in the frame (within the call's ranges `clim`): they permuted, the
rest of memory as at the call but for
`keccak_f`'s stack, given what `B` asks of that. -/
theorem keccakF_call (hkf : ProverAsm.Keccak.X64.Scalar.KeccakFSpecIn)
    (hSk : ProverAsm.Statement.Keccak.keccakFStack + 8 ≤ J.S) (hJ : Start J) {A B : Cut2} (hcA : KCut A)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st)
    (hdf : st.data.df = false) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hw : writesWithin S [(0, 0, frameSize + 8)] = true)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ProverAsm.Statement.Keccak.keccakFSym B.i)) {o : Nat}
    (hdi : reg st1.data .rdi = rspOf J.m0 + BitVec.ofNat 64 o) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (ho : o + 200 ≤ frameSize)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat} {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res [] A B p S lim clim [] = true) (hp : B.rs.length ≤ p)
    (hcl : ∀ q, InRange (rspOf J.m0 + BitVec.ofNat 64 o) 200 q → InLim (A.envAt k g st.data) clim q)
    (hcov : ∀ (d : MachineData) a,
      InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a →
      InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) B.dirty a)
    (hal : ∀ (d : MachineData), ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ (d : MachineData), ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Kept st1.data.dmem st2.data.dmem → st2.data.df = false →
      BytesAt st2.data.dmem (rspOf J.m0 + BitVec.ofNat 64 o) (ProverAsm.Statement.Transcript.lanesBytes
        (LeanVM.Semantics.keccakF1600 (ProverAsm.Statement.Keccak.lanesOf
          (bytesOf st1.data.dmem (rspOf J.m0 + BitVec.ofNat 64 o) 200)))) →
      SameOutside st1.data.dmem st2.data.dmem
        (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) 200 q ∨
          scratch st1.data ProverAsm.Statement.Keccak.keccakFStack q) →
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (J.tr shape) (fun st2 ↦
      At2 k J.m0 8 J.Out H0 B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hpre := hJ.pre
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.1
  have hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.1
  have hr0 := Fragment.region0 hA hcA.r0 st.data
  have hE0 : (A.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hstk.1; have := hJ.s8; omega
  have hfb := Fragment.fragBase_toNat h8
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hE0]
    exact BitVec.add_zero _
  have hk1 : Kept J.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdN := frame_off_toNat hJ (o := o) (by omega)
  have hkS : ProverAsm.Statement.Keccak.keccakFStack = 280 := rfl
  have hts : ∀ t ∈ ProverAsm.Statement.Keccak.keccakFTables, t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++
      ProverAsm.Statement.Build.X64.unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables :=
    fun t ht => List.mem_append_right _ ht
  have hrd : ∀ t ∈ ProverAsm.Statement.Keccak.keccakFTables, ∀ i < t.2.length,
      st1.data.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
        J.m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun t ht i hi => by
    have hr : FillReads .keccak J.y J.a _ := table_reads (hts t ht) hi
    rw [hm.sameOutside_within hA.wf hw _ fun h => not_fillJ_of_frame hpre hJ.s8
      (Fragment.inFrag_of_inLim hr0 hJ.frame_noWrap (by decide) h) (fillJ_of_reads hr)]
    exact Block.reads_same hpre hJ.s8 hcA hA hr
  have hPc : ProverAsm.Statement.Keccak.KeccakFPre st1.data := by
    refine ⟨hm.df.trans hdf, stackOk_below hstk hSk hrsp1 hk1,
      ProverAsm.Bus.X64.LayoutTables.tablesAt_below (tablesAt_of_pre hpre hts (by decide)) hstk.1 hSk
        (by rw [hrsp1]) hrd, ⟨?_, ?_, ?_⟩, fun t ht => ?_⟩
    · rw [hdi]
      intro i hi
      rw [add_off]
      exact hk1 _ (hmap (o + i) (by omega))
    · rw [hdi]
      unfold NoWrap at hnw ⊢
      rw [hdN]
      simp only [frameSize] at hnw ho ⊢
      omega
    · have hst : (ProverAsm.Statement.stackOf st1.data ProverAsm.Statement.Keccak.keccakFStack).toNat =
          (rspOf J.m0).toNat - 288 := by
        unfold ProverAsm.Statement.stackOf
        rw [hrsp1, Fragment.sub_toNat (by rw [hfb, hkS]; have := hstk.1; omega), hfb, hkS]
        omega
      rw [hdi]
      show _ + 200 ≤ _ ∨ _ + (ProverAsm.Statement.Keccak.keccakFStack + 8) ≤ _
      rw [hst, hdN, hkS]
      have := hstk.1
      omega
    · have hap : Apart (Fragment.fragBase J.m0) (frameSize + 8) _ _ := frame_apart_bytes hpre hJ.s8
          (List.length_pos_iff.mpr (by
        simp only [ProverAsm.Statement.Keccak.keccakFTables, List.mem_singleton] at ht; subst ht; decide))
        (tablesAt_of_pre hpre hts (by decide) t ht).2.2.1 fun i hi => .inl (fillJ_of_reads (table_reads (hts t ht) hi))
      rw [hdi]
      unfold Apart at hap ⊢
      rw [hdN]
      rw [hfb] at hap
      omega
  have hstkq : ∀ q, InRange (ProverAsm.Statement.stackOf st1.data ProverAsm.Statement.Keccak.keccakFStack)
      (ProverAsm.Statement.Keccak.keccakFStack + 8) q → J.Rd shape q ∧ J.Wr shape q := fun q h =>
    stack_in hpre hrsp1 hSk q h
  have hacc : (∀ q, ProverAsm.Keccak.X64.Scalar.keccakFRd st1.data q → J.Rd shape q) ∧
      ∀ q, ProverAsm.Keccak.X64.Scalar.keccakFWr st1.data q → J.Wr shape q := by
    refine ⟨fun q h => ?_, fun q h => h.elim (fun h => (hstkq q h).2) fun h => (frame_stk ho (by rwa [hdi] at h)).2⟩
    rcases h with h | h | h
    · exact (hstkq q h).1
    · exact (frame_stk ho (by rwa [hdi] at h)).1
    · obtain ⟨t, ht, hl, hn⟩ : ∃ t ∈ ProverAsm.Statement.Keccak.keccakFTables,
          t.1 = ProverAsm.Statement.Keccak.rcLabel ∧ t.2.length = 192 :=
        ⟨_, List.mem_singleton_self _, rfl, by decide +kernel⟩
      exact .inl (.inl (.inl ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨t, hts t ht, rfl⟩)), by rw [hl, hn]; exact h⟩))
  refine At2.callR hA hm hpc (keccakF_specR hkf) ⟨hPc, hacc.1, hacc.2⟩ rfl hok
      (Rc := scratch st1.data ProverAsm.Statement.Keccak.keccakFStack)
    fun st2 hq => ?_
  obtain ⟨hbytes, ⟨hso, hsaved⟩, hdf2⟩ := hq
  rw [hdi] at hbytes hso
  have hso2 : SameOutside st1.data.dmem st2.data.dmem
      (fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 o) 200 q ∨
        scratch st1.data ProverAsm.Statement.Keccak.keccakFStack q) := hso
  refine ⟨⟨hso2.mono fun q h => ?_, fun a h => .inl (scratch_outB hpre hrsp1 hSk h),
      fun r b n' hr j hj h => ?_, hsaved.2, hsaved.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, hal st2.data, hbd st2.data,
    fun a h => .inl (hcov st2.data a (h.resolve_right id)), hP st2 hsaved.2 hdf2 hbytes hso2⟩
  · rcases h with h | h
    · exact .inl (hcl q h)
    · exact .inr (.inl h)
  · refine hA.outer r b n' hr (by rw [isCut_born hcA]; exact List.not_mem_nil) j hj ?_
    exact scratch_outB hpre hrsp1 hSk h

end

end

end ProverAsm.Layout.FillJob.Keccak
