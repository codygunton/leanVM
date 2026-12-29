module

public import ProverAsm.Layout.FillJob.Jump.StepKit
public import ProverAsm.Layout.FillJob.Lookups
public import ProverAsm.Runtime.LibcWitness.OnceCall
public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# `JUMP`'s row loop: what its steps share

The row loop's cuts (`cR`, the cells' `cC`s, the lookups' `cG`, `cZ`, `cT`, `cM`) keep the regions 0 to 12; a load cut
adds its 8 loaded bytes as region 13 (and 14), new at each edge (`pOf` at most 13). This module gives what each of
their edges asks beyond its walk and its edge check:

- `fresh13`: the new region, of bytes the claims read; `alias_new`, `alias_keep`, `bounds_row`: the target's aliases
  and bounds;
- `eval_cellS`, `cell_facts`: `Memory::cell`'s address and bytes; `ld_leaf`, `load13`, `op4`: loaded words;
- `rowBase_leaf`, `rowIn_leaf`: a row's facts after a leaf;
- `row_next`: `At2.next` for an edge between two of the loop's cuts, given the new regions, aliases, bounds and
  facts.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff FrameAt)

@[expose] public section

/-- A word of 4 bytes is below `2^32`. -/
theorem wordOf4_lt (d : DataMem) (a : BitVec 64) : wordOf d a 4 < 2 ^ 32 := by
  have h := ProverAsm.Commit.X64.LeafHash.sum_bytes_lt (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) 4
  unfold wordOf
  exact h

theorem u32_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : U32At d a v) : v < 2 ^ 32 :=
  h.2 ▸ wordOf4_lt d a

/-! ## Sub-ranges -/

theorem sub_noWrap {b : BitVec 64} {N o n : Nat} (h : NoWrap b N) (hn : 0 < n) (ho : o + n ≤ N) :
    NoWrap (b + BitVec.ofNat 64 o) n := by
  unfold NoWrap at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem not_inRange_of_apart {b c p : BitVec 64} {n m : Nat} (h : Apart b n c m) (hb : NoWrap b n)
    (hc : NoWrap c m) (hp : InRange b n p) : ¬ InRange c m p := fun hq => by
  unfold NoWrap at hb hc
  rw [inRange_iff hb] at hp
  rw [inRange_iff hc] at hq
  unfold Apart at h
  omega

section
variable [Host] {k : Nat} {J : Job}

/-! ## `Memory::cell`'s address -/

omit [Host] in
/-- **The cell's address** in a page at a nonzero address. -/
theorem eval_cellS [Kraken.Labels] {env : Env} {x : Sym} {page : BitVec 64} {c : Nat}
    (hp : env.load 13 0 8 = page) (hp0 : page ≠ 0) (hx : x.eval env = BitVec.ofNat 64 c) :
    (cellS x).eval env = page + BitVec.ofNat 64 (32 * (c % 2 ^ 16)) := by
  have hsh : BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (c % 2 ^ 16)) := by
    apply BitVec.eq_of_toNat_eq
    have h16 : c % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    simp only [BinOp.apply, UnOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [show (5 % 2 ^ 64 % 2 ^ 8 &&& 31) = 5 by decide]
    have e1 : c % 2 ^ 64 % 2 ^ 16 = c % 2 ^ 16 := by
      rw [Nat.mod_mod_of_dvd _ (by decide)]
    rw [e1, Nat.mod_eq_of_lt (a := c % 2 ^ 16) (by omega), Nat.mod_eq_of_lt (a := c % 2 ^ 16) (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hand : BinOp.apply .and .W64 page page = page := by
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
  have hne : CmpOp.apply .eq .W64 page (BitVec.ofNat 64 0) = false := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, beq_eq_false_iff_ne, ne_eq]
    exact hp0
  simp only [cellS, Sym.eval, SBool.eval, hp, hx, hand, hne, hsh, Bool.false_eq_true, ↓reduceIte]
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]

/-! ## `B`'s aliases and bounds from `A`'s -/

theorem eval_var_envAt (c : Cut2) (kk : Nat) (g : Nat → BitVec 64) (d : MachineData) (x : Nat) :
    (Sym.var x).eval (c.envAt kk g d) = g x := rfl

theorem base_envAt {c : Cut2} {r x n : Nat} (h : c.rs[r]? = some (x, n)) (kk : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : (c.envAt kk g d).base r = g x :=
  Env.base_eq (show (c.regions g)[r]? = _ by rw [Cut.regions_get, h, Option.map_some])

/-- **An alias of a new region** whose base ghost and key's value agree. -/
theorem alias_new {c : Cut2} {r x n : Nat} (h : c.rs[r]? = some (x, n)) {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {e : Sym} (he : e.eval (c.envAt kk g d) = g x) :
    e.eval (c.envAt kk g d) = (c.envAt kk g d).base r + BitVec.ofInt 64 0 := by
  rw [base_envAt h, he]
  exact (BitVec.add_zero _).symm


/-- **An alias of `A`** at `B`: the same region (base ghost kept) and a key of the same value. -/
theorem alias_keep {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st : MachineState} {d : MachineData} (hA : At2 k J.m0 8 J.Out H0 A P g st) {e : Sym} {r : Nat} {o : Int}
    (hlk : A.S.aliases.lookup e = some (r, o)) {x nA nB : Nat} (hrA : A.rs[r]? = some (x, nA))
    (hrB : B.rs[r]? = some (x, nB)) (hx : g' x = g x)
    (he : e.eval (B.envAt k g' d) = e.eval (A.envAt k g st.data)) :
    e.eval (B.envAt k g' d) = (B.envAt k g' d).base r + BitVec.ofInt 64 o := by
  rw [he, hA.m.aliases e r o hlk]
  have hbA : (A.envAt k g st.data).base r = g x :=
    Env.base_eq (show (A.regions g)[r]? = _ by rw [Cut.regions_get, hrA, Option.map_some])
  have hbB : (B.envAt k g' d).base r = g' x :=
    Env.base_eq (show (B.regions g')[r]? = _ by rw [Cut.regions_get, hrB, Option.map_some])
  rw [hbA, hbB, hx]

/-- The bounds of the row loop's cuts: the row below 32, the frame and the product's spill table aligned. -/
def rowBounds : List (Sym × Nat) := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]

/-- **The row loop's bounds at `B`** from `A`'s: the row kept, the frame's and the spill table's bases kept. -/
theorem bounds_row {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st : MachineState} {d : MachineData} (hA : At2 k J.m0 8 J.Out H0 A P g st) (hbA : A.bounds = rowBounds)
    (hbB : B.bounds = rowBounds) (h0A : A.rs[0]? = some (17, frameSize + 8)) (h0B : B.rs[0]? = some (17, frameSize + 8))
    (h9A : A.rs[9]? = some (26, 16)) (h9B : B.rs[9]? = some (26, 16)) (h27 : g' 27 = g 27) (h17 : g' 17 = g 17)
    (h26 : g' 26 = g 26) : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  have hb := fun q (hq : q ∈ A.bounds) => hA.m.bounds q.1 q.2 hq
  have b0 : (B.envAt k g' d).base 0 = (A.envAt k g st.data).base 0 := by
    rw [Env.base_eq (show (B.regions g')[0]? = _ by rw [Cut.regions_get, h0B, Option.map_some]),
      Env.base_eq (show (A.regions g)[0]? = _ by rw [Cut.regions_get, h0A, Option.map_some]), h17]
  have b9 : (B.envAt k g' d).base 9 = (A.envAt k g st.data).base 9 := by
    rw [Env.base_eq (show (B.regions g')[9]? = _ by rw [Cut.regions_get, h9B, Option.map_some]),
      Env.base_eq (show (A.regions g)[9]? = _ by rw [Cut.regions_get, h9A, Option.map_some]), h26]
  rw [hbB]
  rw [hbA] at hb
  intro q hq
  simp only [rowBounds, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · have := hb _ (List.mem_cons_self ..)
    simp only [Sym.eval] at this ⊢
    exact (show (B.envAt k g' d).vars 27 = g' 27 from rfl) ▸ h27 ▸ this
  · have := hb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [alignFactAt, Sym.eval] at this ⊢
    rwa [b0]
  · have := hb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [alignFact, Sym.eval] at this ⊢
    rwa [b9]

/-! ## Kept ghosts, new regions, cells -/


omit [Host] in
theorem svKeep_sub {σ : List (Nat × Sym)} {l l' : List Nat} (h : svKeep σ (l ++ l') = true) : svKeep σ l = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_append_left _ hx)

/-- **The aligned operands**: the reduction's constant at `240(%rsp)` and the product's lookup, 16-byte aligned. -/
theorem aligned (hJ : Start J) {B : Cut2} (h0 : B.rs[0]? = some (17, frameSize + 8)) (h9 : B.rs[9]? = some (26, 16))
    {g' : Nat → BitVec 64} {d : MachineData} (h17 : g' 17 = Fragment.fragBase J.m0)
    (h26 : g' 26 = addrOf ".LCPI426_0") :
    ((alignFactAt 0 248 16).1.eval (B.envAt k g' d)).toNat < (alignFactAt 0 248 16).2 ∧
      ((alignFact 9 16).1.eval (B.envAt k g' d)).toNat < (alignFact 9 16).2 := by
  have hpre := hJ.pre
  have hb0 : (B.envAt k g' d).base 0 = g' 17 := base_envAt h0 k g' d
  have hb9 : (B.envAt k g' d).base 9 = g' 26 := base_envAt h9 k g' d
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.1
  have h16 : (rspOf J.m0).toNat % 16 = 0 := hpre.2.2.2.2.2.2.2.2.2
  have hal : (addrOf ".LCPI426_0").toNat % 16 = 0 := by
    have := (hpre.2.1.2.2.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _ lut_mem))).2
    rwa [show ProverAsm.Statement.tableAlign ".LCPI426_0" = 16 by decide] at this
  have hand : ∀ x : BitVec 64, (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := fun x => by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · show (BinOp.apply .and .W64 ((B.envAt k g' d).base 0 + BitVec.ofInt 64 248) (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [hand, hb0, h17, show BitVec.ofInt 64 248 = BitVec.ofNat 64 248 from rfl]
    have hS0 := hstk.1
    have := hJ.s8
    have hfb := Fragment.fragBase_toNat (m := J.m0) (by omega)
    unfold NoWrap at hnw
    rw [BitVec.toNat_add, hfb, BitVec.toNat_ofNat]
    simp only [frameSize] at hnw
    rw [Nat.mod_eq_of_lt (a := 248) (by decide),
      Nat.mod_eq_of_lt (a := (rspOf J.m0).toNat - 8 + 248) (b := 2 ^ 64) (by omega)]
    omega
  · show (BinOp.apply .and .W64 ((B.envAt k g' d).base 9 + BitVec.ofInt 64 0) (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [hand, hb9, h26, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hal]
    decide

omit [Host] in
/-- `keepOk` from the ghosts an edge keeps, a list holding `17` and `keepG`. -/
theorem keepOk_of {σ : List (Nat × Sym)} {l : List Nat} (h : svKeep σ l = true)
    (hs : (17 :: keepG).all (· ∈ l) = true) : keepOk σ = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (of_decide_eq_true (List.all_eq_true.mp hs x hx))

omit [Host] in
theorem svKeep_of {σ : List (Nat × Sym)} {l l' : List Nat} (h : svKeep σ l = true) (hs : l'.all (· ∈ l) = true) :
    svKeep σ l' = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (of_decide_eq_true (List.all_eq_true.mp hs x hx))

/-- **The ghosts an edge keeps.** -/
theorem gOf_svKeep {σ : List (Nat × Sym)} {l : List Nat} (h : svKeep σ l = true) {c : Cut2} {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {x : Nat} (hx : x ∈ l) : gOf σ (c.envAt kk g d) x = g x :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h x hx))

/-- **A new region 13 of 8 bytes the claims read**, `B`'s only new one. -/
theorem fresh13 (hJ : Start J) {B : Cut2} (hB : RowCut B) (hlen : B.rs.length = 14) (h13 : B.rs[13]? = some (35, 8))
    {d : MachineData} (hk : Kept J.m0.dmem d.dmem) {g' : Nat → BitVec 64} (h17 : g' 17 = Fragment.fragBase J.m0)
    (hnw : NoWrap (g' 35) 8) (hr : ∀ i < 8, Rd J (g' 35 + BitVec.ofNat 64 i)) : Fresh2 J.m0 d J.Out B g' 13 :=
  fresh_reads hJ.pre hJ.s8 hB hk (by decide) hlen h17 fun b n hb => by
    rw [Cut.regions_get, h13, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by decide, hnw, hr⟩

/-- **A page and its cell**: at a page of the memory, its address nonzero, the cell's 8 bytes bytes the claims read,
not wrapping, holding the cell's word's low limb. -/
theorem cell_facts (hJ : Start J) {c : Nat} (hpgs : c / 2 ^ 16 < J.a.mem.pages.size) :
    J.a.pages (c / 2 ^ 16) ≠ 0 ∧ NoWrap (J.a.pages (c / 2 ^ 16) + BitVec.ofNat 64 (32 * (c % 2 ^ 16))) 8 ∧
      (∀ i < 8, Rd J (J.a.pages (c / 2 ^ 16) + BitVec.ofNat 64 (32 * (c % 2 ^ 16)) + BitVec.ofNat 64 i)) ∧
      ∀ u < 8, J.m0.dmem.get? (J.a.pages (c / 2 ^ 16) + BitVec.ofNat 64 (32 * (c % 2 ^ 16)) + BitVec.ofNat 64 u) =
        some (Sym.byteOf (kWord ((jctx J.a).mem c |>.limb 0)) u) := by
  obtain ⟨-, -, ⟨ma, -, hcells⟩, -⟩ := FillInv32.ctxAt_reads hJ.pre.2.1
  obtain ⟨-, -, hnz, hpnw, -⟩ := hcells.2.2.2.2 _ hpgs
  obtain ⟨-, -, hby⟩ := CellsAt.cell hcells hpgs
  obtain ⟨hby, hrd⟩ := BytesAt.of_restrictTo hby
  rw [length_wordBytes8] at hrd
  refine ⟨fun h => hnz (by rw [h]; rfl), ?_, fun i hi => .inr (hrd i hi), fun u hu => ?_⟩
  · have h16 : c % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    unfold NoWrap at hpnw ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32 * (c % 2 ^ 16)) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hby u (by rw [length_wordBytes8]; exact hu)]
    exact congrArg some (toBytes_getElem (J.a.mem.cell c).word.c0 (u := u) (by rw [length_toBytes]; exact hu))

/-- **The 8 bytes at a ghost after a leaf**: bytes the claims read, the start's. -/
theorem ld_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) (hC : Common J g st.data)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) {bf : Bool} (hw : shape.frameOk bf Sy = true)
    {g' : Nat → BitVec 64} {x : Nat} {a w : BitVec 64} (hx : g' x = a) (hr : ∀ i < 8, Rd J (a + BitVec.ofNat 64 i))
    (hb : ∀ u < 8, J.m0.dmem.get? (a + BitVec.ofNat 64 u) = some (Sym.byteOf w u)) : Ld x w g' st'.data :=
  fun u hu => by rw [hx, rd_leaf hJ hc hA hC hm hw (hr u hu), hb u hu]

/-- **The page at region 13** of a page's load cut: the 8 bytes `Ld` gives. -/
theorem load13 {c : Cut2} (h13 : c.rs[13]? = some (35, 8)) {g : Nat → BitVec 64} {d : MachineData} {w : BitVec 64}
    (hL : Ld 35 w g d) : (c.envAt k g d).load 13 0 8 = w :=
  load8_of_bytes fun u hu => by rw [base_envAt h13, Nat.zero_add]; exact hL u hu

/-- **A `u32` of the row's `Op`** (region 12, 48 bytes at ghost 34) at a row-loop cut: as at the start. -/
theorem op4 {c : Cut2} (hc : RowCut c) (h12 : c.rs[12]? = some (34, 48)) (h0 : 0 ∉ c.ro)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c P g st) (hmap : Mapped J.m0.dmem (g 34) 48) {o : Nat} (ho : o + 4 ≤ 48) {v : Nat}
    (hv : U32At J.m0.dmem (off (g 34) o) v) : (Sym.load 12 o 4).eval (c.envAt k g st.data) = BitVec.ofNat 64 v := by
  have hr12 : (c.regions g)[12]? = some (g 34, 48) := by rw [Cut.regions_get, h12, Option.map_some]
  refine ProverAsm.Runtime.LibcWitness.load4_of_wordAt ?_
  rw [Env.base_eq hr12]
  refine wordAt_agree hv fun i hi => ?_
  rw [off_off]
  have hi' : o + i < 48 := by omega
  -- a byte of a read-only region is the start's
  refine hA.frame _ fun h => ?_
  rcases h with h | h | h | h
  · rw [isCut_dirty hc] at h
    have hF := inLim_frame hc hA h
    have hd := hA.wf.disjointOf 0 12 _ _ _ _ h0 (by decide) (frame_region hc hA st.data) hr12
    unfold InFrameB at hF
    exact not_inRange_of_apart hd (hA.wf.noWrap 0 _ _ (frame_region hc hA st.data)) (hA.wf.noWrap 12 _ _ hr12) hF
      (inRange_off _ hi')
  · exact h
  · exact hA.outer 12 _ _ hr12 (by rw [isCut_born hc]; exact List.not_mem_nil) _ hi' h
  · have := hmap _ hi'
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **`RowBase` after a leaf** that keeps the row, its row's region, the rows' count and the start's ghosts, and
leaves the buffer alone. -/
theorem rowBase_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : shape.frameOk true Sy = true)
    {σ : List (Nat × Sym)} (hkp : keepOk σ = true) (hrg : svKeep σ [27, 33, 220, 225] = true) {j : Nat}
    (h : RowBase J j g st.data) : RowBase J j (gOf σ (c.envAt k g st.data)) st'.data := by
  have e : ∀ x ∈ [27, 33, 220, 225], gOf σ (c.envAt k g st.data) x = g x := fun x hx => gOf_svKeep hrg hx
  obtain ⟨hC, h27, hjl, h220, h225, hbuf, hrow, hrr⟩ := h
  exact ⟨common_leaf hJ hc hA hm hw hC fun x hx => gOf_keep hkp (List.mem_cons_of_mem _ hx),
    by rw [e 27 (by decide)]; exact h27, hjl, by rw [e 220 (by decide)]; exact h220,
    by rw [e 225 (by decide)]; exact h225, buf_leaf hJ hc hA hm hw hbuf, by rw [e 33 (by decide)]; exact hrow,
    by rw [e 33 (by decide)]; exact hrr⟩

/-- **`RowIn` after a leaf** that keeps `rowG` and the start's ghosts and leaves the buffer alone. -/
theorem rowIn_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : shape.frameOk true Sy = true)
    {σ : List (Nat × Sym)} (hkp : keepOk σ = true) (hrg : svKeep σ rowG = true) {j : Nat}
    (h : RowIn J j g st.data) : RowIn J j (gOf σ (c.envAt k g st.data)) st'.data := by
  have e : ∀ x ∈ rowG, gOf σ (c.envAt k g st.data) x = g x := fun x hx => gOf_svKeep hrg hx
  obtain ⟨hB, h229, hprog, h34, hOp⟩ := h
  exact ⟨rowBase_leaf hJ hc hA hm hw hkp (svKeep_of hrg (by decide)) hB, by rw [e 229 (by decide)]; exact h229,
    hprog, by rw [e 34 (by decide)]; exact h34, by rw [e 34 (by decide)]; exact hOp⟩

omit [Host] in
/-- **The measure falls** from a row-loop cut to a later one of the same row. -/
theorem mu_lt_row {n n' : Nat} (h0 : n ≠ 0) (h53 : n < 53 ∨ n = 56) (h0' : n' ≠ 0) (h53' : n' < 53 ∨ n' = 56)
    {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h27 : g' 27 = g 27) (hr : rank n < rank n') (hr40 : rank n' ≤ 40) :
    μ J n' g' d' < μ J n g d := by
  simp only [μ, h0, h53, h0', h53', ↓reduceIte, h27]
  omega

/-! ## An edge of the loop -/

/-- **A leaf of a cut at another**, its regions below `p` inherited: `At2.next` given the new regions, `B`'s aliases
and bounds and facts. -/
theorem row_next {A B : Cut2} (hcA : RowCut A) (hcB : RowCut B) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    {p : Nat} (hok : edgeOk2 σ A B p S dirtyAll = true) (hkp : keepOk σ = true)
    (hfr : Fresh2 J.m0 st'.data J.Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k J.m0 8 J.Out H0 B P' (gOf σ (A.envAt k g st.data)) st' :=
  hA.next hm hpc hok hfr hal hbd
    (fun a h => dirty_cov (H := H0) hcA hcB (gOf_keep hkp (by decide)) (fun _ hq => hq) a h fun _ h => h) hP

end

end

end ProverAsm.Layout.FillJob.Jump
