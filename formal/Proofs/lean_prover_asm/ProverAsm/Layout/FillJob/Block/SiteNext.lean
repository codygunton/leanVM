module

public import ProverAsm.Layout.FillJob.Block.ClmulLeaf
public import ProverAsm.Layout.FillJob.Block.Buf
public import ProverAsm.Layout.FillJob.Block.Rows

/-!
# The fills' block closures: a site's walks

A table's sites (`Sites`) whose cuts have the shared layout (`GCut`, `CCut`, `RCut`, `LoCut`: the row as region 6,
its address in ghost 90; `gpow[x]`'s word, `TABLES`' buffers, `TABLES[0]` as regions 7 and 8) and whose index at site
`s`'s cuts is `X.idx s` (`SiteIx`).

- the values at a site's cuts: `gC_val`, `loC_val` (`rC_val` in `Block.Site`), the `Once` word's test (`once_cut`);
- the leaves at a site's start: `next_g` (`gpow[x]`'s load), `next_c` (past the `Once` word).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Bus.X64.Coarsen (add64)
open ProverAsm.Model.Witness.Tables (runRows)

@[expose] public section

/-! ## A site's cuts -/

/-- The row's alias at a site's cuts: ghost 90, its address, region 6's base. -/
def siteAl : List (Sym × Nat × Int) := [(.var 90, 6, 0)]

/-- **A site's `gpow[x]` load**, index `e`: the row, `gpow[x]`'s word (ghost 39, region 7). -/
def GCut (sh : Shape) (c : Cut2) (e : Sym) : Prop :=
  sh.IsCut c = true ∧ c.rs = baseRs sh.fs sh.sz ++ [(23, sh.rowSz), (39, 8)] ∧
    c.aliases = siteAl ++ [(.bin .add .W64 (.var 42) (.bin .mul .W64 e (.lit 8)), 7, 0)] ∧ c.bounds = [(.var 26, 32)]

/-- **A site's cut past the `Once` word**, index `e`: the row, `TABLES`' buffers (ghosts 40, 41, regions 7, 8). -/
def CCut (sh : Shape) (c : Cut2) (e : Sym) : Prop :=
  sh.IsCut c = true ∧ c.rs = baseRs sh.fs sh.sz ++ [(23, sh.rowSz), (40, 524288), (41, 524288)] ∧
    c.aliases = siteAl ++ [(.load 5 8 8, 7, 0), (.load 5 32 8, 8, 0)] ∧ c.bounds = [(.var 26, 32)] ++ bdOf e

/-- **A site's cut after `clmul`'s call**: the row. -/
def RCut (sh : Shape) (c : Cut2) : Prop :=
  sh.IsCut c = true ∧ c.rs = baseRs sh.fs sh.sz ++ [(23, sh.rowSz)] ∧ c.aliases = siteAl ∧ c.bounds = [(.var 26, 32)]

/-- **A site's `TABLES[0][x]` load**: the row, `TABLES[0]` (ghost 40, region 7), `x < 2^16` (ghost 50). -/
def LoCut (sh : Shape) (c : Cut2) : Prop :=
  sh.IsCut c = true ∧ c.rs = baseRs sh.fs sh.sz ++ [(23, sh.rowSz), (40, 524288)] ∧
    c.aliases = siteAl ++ [(.load 5 8 8, 7, 0)] ∧ c.bounds = [(.var 26, 32), (.var 50, 65536)]

/-- `TABLES`' `Once` word is not `0`, as the walks test it. -/
def onceS : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 5 48 4) (.load 5 48 4)) (.lit 0))

/-- `a ≤ b`, unsigned, as the walks test it (`cmp`, `jbe`). -/
def leS (a b : Sym) : SBool := .or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)

/-- `a > b`, unsigned, as the walks test it (`cmp`, `ja`). -/
def gtS (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

/-- Index `e`'s `TABLES[0]` index `x mod 2^16`, as the walks compute it. -/
def loIx (e : Sym) : Sym := .un (.zext .W16) .W32 e

/-- Index `e`'s `TABLES[1]` index `x / 2^16`, as the walks compute it. -/
def hiIx (e : Sym) : Sym := .bin .shr .W32 (.un .trunc .W32 e) (.lit 16)

/-- `x / 2^16 = 0`, as the walks test it. -/
def c16 (e : Sym) : SBool := .cmp .eq .W32 (hiIx e) (.lit 0)

/-- What an edge to a `gpow[x]` load sets, the next index `nx` at the edge's start: `gpow`'s buffer, the word's
address, `gpow`'s length `L` but at the last site. -/
def gIs (nx L : Sym) (last : Bool) : List (Nat × Sym) :=
  [(42, .load 3 40 8), (39, .bin .add .W64 (.load 3 40 8) (.bin .mul .W64 nx (.lit 8)))] ++
    (if last then [] else [(43, L)])

/-- What an edge past the `Once` word sets: `TABLES`' buffers. -/
def tIs : List (Nat × Sym) := [(40, .load 5 8 8), (41, .load 5 32 8)]

/-- **A table's sites' indices**: site `s`'s index at its cuts (`idx s`), from the row's facts before it; the row's
address (ghost 90); every site's index below `2^32`, in a block of the shape. -/
structure SiteIx [Kraken.Labels] (sh : Shape) (K : Sites) where
  idx : Nat → Sym
  idx_eval : ∀ {B : Blk} {j s : Nat} {g : Nat → BitVec 64} {d : MachineData} (E : Env), 1 ≤ s → K.TF B j s g d →
    E.vars = g → (idx s).eval E = BitVec.ofNat 64 (K.x B j s)
  row90 : ∀ {B : Blk} {j s : Nat} {g : Nat → BitVec 64} {d : MachineData}, K.TF B j s g d → g 90 = g 23
  x_lt : ∀ {B : Blk} {j s : Nat} {g : Nat → BitVec 64} {d : MachineData}, B.Pre sh → K.TF B j s g d →
    ∀ s', K.x B j s' < 2 ^ 32

theorem ofNat_lt64 {x : Nat} (h : x < 2 ^ 32) : x < 2 ^ 64 := by omega

/-! ## Index arithmetic -/

/-- **The `TABLES[0]` index**: `x mod 2^16`. -/
theorem loIx_eval [Kraken.Labels] {env : Env} {e : Sym} {x : Nat} (hx : e.eval env = BitVec.ofNat 64 x) :
    ((loIx e).eval env).toNat = x % 2 ^ 16 := by
  show (UnOp.apply (.zext .W16) .W32 (e.eval env)).toNat = _
  rw [hx]
  simp [UnOp.apply, ext, low, Width.bits]
  omega

/-- **The `TABLES[1]` index**, of an index `x < 2^32`: `x / 2^16`. -/
theorem hiIx_eval [Kraken.Labels] {env : Env} {e : Sym} {x : Nat} (hx : e.eval env = BitVec.ofNat 64 x)
    (hx32 : x < 2 ^ 32) : (hiIx e).eval env = BitVec.ofNat 64 (x / 2 ^ 16) := by
  show BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (e.eval env)) (BitVec.ofNat 64 16) = _
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, UnOp.apply, ext, low, shiftCount, shiftMask, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

/-- **`x / 2^16 = 0`**, as the walks test it, of an index `x < 2^32`. -/
theorem c16_eval [Kraken.Labels] {env : Env} {e : Sym} {x : Nat} (hx : e.eval env = BitVec.ofNat 64 x)
    (hx32 : x < 2 ^ 32) : (c16 e).eval env = decide (x / 2 ^ 16 = 0) := by
  simp only [c16, SBool.eval, Sym.eval]
  rw [hiIx_eval hx hx32]
  simp only [CmpOp.apply, low, Width.bits]
  have hlt : x / 2 ^ 16 < 2 ^ 16 := by omega
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h
    rw [h]

/-- The ghosts `Cfg.gC` gives past `clmul`'s call: but the product's words (44, 45), the edge's. -/
theorem gC_clmul [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {x : Nat} (h44 : x ≠ 44)
    (h45 : x ≠ 45) : Cfg.gC σ [(.rax, 44), (.rdx, 45)] [] env d x = gOf σ env x := by
  simp only [Cfg.gC, List.find?, gOf]
  rw [show (44 == x) = false from beq_false_of_ne (Ne.symm h44),
    show (45 == x) = false from beq_false_of_ne (Ne.symm h45)]

/-- A cut's region `r`'s base, ghost `v`. -/
theorem base_of [Kraken.Labels] [Host] {k : Nat} {c : Cut2} {r v n : Nat} (h : c.rs[r]? = some (v, n))
    (g : Nat → BitVec 64) (d : MachineData) : (c.envAt k g d).base r = g v := by
  show (((c.regions g)[r]?).map (·.1)).getD 0 = g v
  rw [Cut.regions_get, h]
  rfl

/-- A cut's alias, its aliases given. -/
theorem alias_of {c : Cut2} {l : List (Sym × Nat × Int)} (h : c.aliases = l) {x : Sym} {r : Nat} {o : Int}
    (hx : l.lookup x = some (r, o)) : c.S.aliases.lookup x = some (r, o) := by
  show c.aliases.lookup x = _
  rw [h]
  exact hx

section
variable [Kraken.Labels] {sh : Shape} {K : Sites} {B : Blk}

/-- **A site's facts** from the row's (`RowF`, its ghosts kept), the table's and the phase's. -/
theorem site_of {s ph j : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (hgh : Gh sh B g)
    (hrow : RowF sh B j g d) (hk : ∀ x ∈ rowKeep, g' x = g x) (hcom : Com sh B d')
    (hbuf : BufAt d'.dmem (B.bufA sh) (B.bufAt sh j)) (hT : K.TF B j s g' d')
    (hph : PhaseF B (K.x B j s) (s == K.last) ph g' d') : AtSite sh K B s ph g' d' := by
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  obtain ⟨g26, hjc, g27, g36, -⟩ := hrow
  exact ⟨⟨(hk 18 (by decide)).trans g18, (hk 19 (by decide)).trans g19, (hk 20 (by decide)).trans g20,
    (hk 21 (by decide)).trans g21, (hk 22 (by decide)).trans g22⟩, hcom, j,
    ⟨by rw [hk 26 (by decide)]; exact g26, hjc, (hk 27 (by decide)).trans g27, by rw [hk 36 (by decide)]; exact g36,
      hbuf⟩, hT, hph⟩

omit [Kraken.Labels] in
/-- **`j < 32`**, a row of the block. -/
theorem row_lt32 {j : Nat} {g : Nat → BitVec 64} {d : MachineData} (hrow : RowF sh B j g d) : (g 26).toNat < 32 := by
  have := hrow.1
  have := hrow.2.1
  have : B.cnt sh ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
  omega

/-- **`gpow` in `ctx`**, in the memory restricted to the bytes the claims read: its buffer and length, its words
bytes the claims read. -/
theorem gpow_reads (hpre : B.Pre sh) :
    ∃ gb : BitVec 64, UsizeAt (restrictTo B.m0.dmem B.a.reads) (off B.y.ctx 40) gb.toNat ∧
      UsizeAt (restrictTo B.m0.dmem B.a.reads) (off B.y.ctx 48) B.a.gpow.size ∧
      KsAt B.m0.dmem gb B.a.gpow.toList ∧ ∀ i < 8 * B.a.gpow.size, B.a.reads (gb + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, ⟨gb, hgb, hlen, hks⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨hks', hR⟩ := KsAt.of_restrictTo hks
  exact ⟨gb, hgb, hlen, hks', fun i hi => hR i (by simpa using hi)⟩

end

/-! ## The values at a site's cuts -/

section
variable [Host] {sh : Shape} {K : Sites} {k : Nat} {B : Blk} {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **`ctx`'s `gpow`** at a cut of the shape: its buffer and length as loaded. -/
theorem gpow_cut (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut A = true)
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) A P g st)
    (g20 : g 20 = B.y.ctx) :
    ∃ gb : BitVec 64, (A.envAt k g st.data).load 3 40 8 = gb ∧
      (A.envAt k g st.data).load 3 48 8 = BitVec.ofNat 64 B.a.gpow.size ∧ B.a.gpow.size < 2 ^ 64 ∧
      KsAt B.m0.dmem gb B.a.gpow.toList ∧ ∀ i < 8 * B.a.gpow.size, B.a.reads (gb + BitVec.ofNat 64 i) := by
  obtain ⟨gb, hgbR, hlenR, hks, hksR⟩ := gpow_reads hpre
  have hr3 : (A.envAt k g st.data).regions[3]? = some (g 20, sh.sz.2.2.1) := by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, isCut_rs hc (by decide)]
    rfl
  have hgbE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 40) gb.toNat := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hgbR
  have hlenE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 48) B.a.gpow.size := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hlenR
  refine ⟨gb, ?_, ProverAsm.Bus.X64.Coarsen.load_usize hr3 hlenE, hlenR.1, hks, hksR⟩
  rw [ProverAsm.Bus.X64.Coarsen.load_usize hr3 hgbE, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`TABLES`' `Once` word** at a cut of the shape is `0`, as the walks test it. -/
theorem once_cut (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut A = true) (g22 : g 22 = addrOf gPowTablesLabel)
    (hcom : Com sh B st.data) : onceS.eval (A.envAt k g st.data) = false := by
  have hb5 : (A.envAt k g st.data).base 5 = addrOf gPowTablesLabel :=
    (Env.base_eq (region5 (k := k) hc g22 st.data)).trans rfl
  have hw : WordAt (A.envAt k g st.data).mem0 ((A.envAt k g st.data).base 5 + BitVec.ofNat 64 48) 4 0 := by
    rw [hb5]; exact built_of hpre hS8 hcom.2.1
  have h := once_eval hw
  simp only [SBool.eval] at h
  simp only [onceS, SBool.eval, h, Bool.not_true]

/-- **The value at `gpow[x]`'s load**: `gpow[x]`. -/
theorem gC_val {c : Cut2} {e : Sym} (hG : GCut sh c e)
    (hA : At2 k B.m0 8 (B.Out sh) H c P g st) {xv : Nat} {last : Bool}
    (hph : PhaseF B xv last 0 g st.data) (hx : e.eval (c.envAt k g st.data) = BitVec.ofNat 64 xv) :
    (Sym.load 7 0 8).eval (c.envAt k g st.data) = kWord ((B.a.ctx sh.kind).gAt xv) := by
  obtain ⟨hlt, -, hks⟩ := hph
  have hal := hA.m.aliases (.bin .add .W64 (.var 42) (.bin .mul .W64 e (.lit 8))) 7 0
    (alias_of hG.2.2.1 (by simp [siteAl, List.lookup]; rfl))
  rw [ofInt_zero, BitVec.add_zero] at hal
  have hb : (c.envAt k g st.data).base 7 + BitVec.ofNat 64 0 = off (g 42) (8 * xv) := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← hal]
    show BinOp.apply .add .W64 (g 42) (BinOp.apply .mul .W64 (e.eval _) (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, hx, mul8_eq]
  show Env.load _ 7 0 8 = _
  rw [load_word (x := B.a.gpow[xv]) (by rw [hb]; exact gpow_word hks hlt)]
  exact congrArg kWord (gAt_of_lt (B.a.ctx sh.kind) hlt).symm

/-- **The value at `TABLES[0][x]`'s load**: `g^x`. -/
theorem loC_val (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {c : Cut2} (hL : LoCut sh c)
    (hA : At2 k B.m0 8 (B.Out sh) H c P g st)
    (g22 : g 22 = addrOf gPowTablesLabel) (hcom : Com sh B st.data) {xv : Nat} {last : Bool}
    (hph : PhaseF B xv last 4 g st.data) :
    (Sym.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8).eval (c.envAt k g st.data) =
      kWord ((B.a.ctx sh.kind).gAt xv) := by
  obtain ⟨hle, h50, hx16⟩ := hph
  have hrt := hcom.2.1
  obtain ⟨b0, hu0, -, -, hw0, -⟩ := tables_buf hpre hS8 hrt (k := 0) (by decide)
  have hal : (c.envAt k g st.data).load 5 8 8 = (c.envAt k g st.data).base 7 + BitVec.ofInt 64 0 :=
    hA.m.aliases (.load 5 8 8) 7 0 (alias_of hL.2.2.1 (by simp [siteAl, List.lookup]; rfl))
  rw [ofInt_zero, BitVec.add_zero, tables_load hL.1 g22 hu0 rfl] at hal
  have h8 : (BinOp.apply .mul .W64 (g 50) (BitVec.ofNat 64 8)).toNat = 8 * xv := by
    rw [mul64, h50, mul8_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show Env.load _ 7 (0 + (BinOp.apply .mul .W64 (g 50) (BitVec.ofNat 64 8)).toNat) 8 = _
  have hw := hw0 xv hx16
  rw [show 2 ^ (16 * 0) * xv = xv by simp] at hw
  rw [h8, Nat.zero_add, load_word (x := LeanVM.Parameters.g ^ xv) (by rw [← hal]; exact hw)]
  exact congrArg kWord (gAt_of_le (B.a.ctx sh.kind) hle).symm

/-- **A `TABLES` word** at a cut past the `Once` word, table `t < 2`, at index `i < 2^16` the walk computes,
region `7 + t`
its buffer. -/
theorem tables_arg (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {c : Cut2} {e : Sym} (hC : CCut sh c e)
    (hA : At2 k B.m0 8 (B.Out sh) H c P g st)
    (g22 : g 22 = addrOf gPowTablesLabel) (hcom : Com sh B st.data) {t : Nat} (ht : t < 2)
    {ix : Sym} {i : Nat} (hi : (ix.eval (c.envAt k g st.data)).toNat = i) (hi16 : i < 2 ^ 16) :
    (Sym.loadx (7 + t) 0 (.bin .mul .W64 ix (.lit 8)) 8).eval (c.envAt k g st.data) =
      kWord (LeanVM.Parameters.g ^ (2 ^ (16 * t) * i)) := by
  have hrt := hcom.2.1
  obtain ⟨b, hu, -, -, hw, -⟩ := tables_buf hpre hS8 hrt (k := t) ht
  have hal : (c.envAt k g st.data).load 5 (24 * t + 8) 8 =
      (c.envAt k g st.data).base (7 + t) + BitVec.ofInt 64 0 := by
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact hA.m.aliases (.load 5 8 8) 7 0 (alias_of hC.2.2.1 (by simp [siteAl, List.lookup]; rfl))
    · exact hA.m.aliases (.load 5 32 8) 8 0 (alias_of hC.2.2.1 (by simp [siteAl, List.lookup]; rfl))
  rw [ofInt_zero, BitVec.add_zero, tables_load hC.1 g22 hu rfl] at hal
  have h8 : (BinOp.apply .mul .W64 (ix.eval (c.envAt k g st.data)) (BitVec.ofNat 64 8)).toNat = 8 * i := by
    rw [mul64, BitVec.toNat_mul, hi, BitVec.toNat_ofNat]
    omega
  show Env.load _ (7 + t) (0 + (BinOp.apply .mul .W64 (ix.eval _) (BitVec.ofNat 64 8)).toNat) 8 = _
  rw [h8, Nat.zero_add]
  exact load_word (x := LeanVM.Parameters.g ^ (2 ^ (16 * t) * i)) (by rw [← hal]; exact hw i hi16)

end

/-! ## A leaf to a site's start -/

section
variable [Host] {sh : Shape} {K : Sites} {k : Nat} {B : Blk} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {Sy : SState}
  {σ : List (Nat × Sym)}

/-- The row region's base at a site's cut: ghost 23. -/
theorem base6 {c : Cut2} {l : List (Nat × Nat)} (hrs : c.rs = baseRs sh.fs sh.sz ++ (23, sh.rowSz) :: l)
    (g' : Nat → BitVec 64) (d : MachineData) : (c.envAt k g' d).base 6 = g' 23 :=
  base_of (by rw [hrs]; rfl) g' d

/-- The row's alias at a site's cut. -/
theorem siteAl_ok {c : Cut2} {l : List (Nat × Nat)} (hrs : c.rs = baseRs sh.fs sh.sz ++ (23, sh.rowSz) :: l)
    {g' : Nat → BitVec 64} {d : MachineData} (h90 : g' 90 = g' 23) :
    (Sym.var 90).eval (c.envAt k g' d) = (c.envAt k g' d).base 6 + BitVec.ofInt 64 0 := by
  rw [ofInt_zero, BitVec.add_zero, base6 hrs]
  exact h90

/-- **A leaf at a site's `gpow[x]` load** `Bg`, site `s`, `x` below `gpow`'s length, the edge setting `gpow`'s
buffer, the word's address and, but at the last site, length (`gIs`), the next index `nx` at the leaf's start. -/
theorem next_g (X : SiteIx sh K) (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut A = true) {Bg : Cut2} {s : Nat}
    (hs : 1 ≤ s) (hBg : GCut sh Bg (X.idx s))
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) A P g st)
    {j : Nat} (hgh : Gh sh B g) (hcom : Com sh B st.data) (hrow : RowF sh B j g st.data) {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + Bg.i))
    (hok : edgeOk2 σ A Bg 7 Sy (dirtyAll sh.fs) = true) (hf : sh.frameOk true Sy = true)
    (hkeep : svKeep σ rowKeep = true) {nx L : Sym} (his : svIs σ (gIs nx L (s == K.last)) = true)
    (hnx : nx.eval (A.envAt k g st.data) = BitVec.ofNat 64 (K.x B j s))
    (hL : L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size) (hlt : K.x B j s < B.a.gpow.size)
    (hT : (∀ q, B.a.reads q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      K.TF B j s (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k B.m0 8 (B.Out sh) (fun _ _ => False) Bg (AtSite sh K B s 0)
      (gOf σ (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have hk : ∀ x ∈ rowKeep, g' x = g x := fun x hx => gOf_svKeep hkeep hx
  obtain ⟨gb, hl40, -, hlen, hks, hksR⟩ := gpow_cut hpre hS8 hc hA hgh.2.2.1
  have mem : ∀ q ∈ gIs nx L (s == K.last), g' q.1 = q.2.eval E := fun q hq => gOf_svIs his hq
  have h42 : g' 42 = gb := (mem (42, .load 3 40 8) (by simp [gIs])).trans hl40
  have h39 : g' 39 = gb + BitVec.ofNat 64 (K.x B j s) * BitVec.ofNat 64 8 := by
    rw [mem (39, .bin .add .W64 (.load 3 40 8) (.bin .mul .W64 nx (.lit 8))) (by simp [gIs])]
    show BinOp.apply .add .W64 (E.load 3 40 8) (BinOp.apply .mul .W64 (nx.eval E) (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, hl40, hnx]
  have hnwG : NoWrap gb (8 * B.a.gpow.size) := by have h := hks.1; simpa using h
  have hrd : ∀ q, B.a.reads q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h =>
    reads_move hpre hS8 hc hA hm hf h
  have hTF := hT hrd
  have hix : (X.idx s).eval (Bg.envAt k g' st'.data) = BitVec.ofNat 64 (K.x B j s) :=
    X.idx_eval _ hs hTF rfl
  have h43 : (s == K.last) = false → (g' 43).toNat = B.a.gpow.size := fun h => by
    rw [mem (43, L) (by simp [gIs, h]), hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hks' : KsAt st'.data.dmem (g' 42) B.a.gpow.toList := by
    rw [h42]
    exact ksAt_agree hks fun i hi => leaf_reads hpre hS8 hc hA hm hf
      (hksR i (by have h := hi; simp only [Array.length_toList] at h; exact h))
  refine enter_g hpre hS8 hc hBg.1 hBg.2.1 hA hm hpc hok (hk 17 (by decide)) h39 hlt hnwG hksR (fun q hq => ?_)
      (fun q hq => ?_)
    (site_of hgh hrow hk (com_leaf hpre hc hA hcom hm hf) (buf_leaf hpre hc hA hrow.2.2.2.2 hm hf) hTF
      ⟨hlt, h43, hks'⟩)
  · rw [hBg.2.2.1] at hq
    simp only [siteAl, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact siteAl_ok hBg.2.1 (X.row90 hTF)
    · show BinOp.apply .add .W64 (g' 42) (BinOp.apply .mul .W64 ((X.idx s).eval _) (BitVec.ofNat 64 8)) =
        (Bg.envAt k g' st'.data).base 7 + BitVec.ofInt 64 0
      rw [ofInt_zero, BitVec.add_zero, base_of (v := 39) (n := 8) (by rw [hBg.2.1]; rfl), add64, mul64, hix, h39,
        h42]
  · rw [hBg.2.2.2] at hq
    simp only [List.mem_singleton] at hq
    subst hq
    show (g' 26).toNat < 32
    rw [hk 26 (by decide)]
    exact row_lt32 hrow

/-- **A leaf at a site's cut past the `Once` word** `Bc`, site `s`, the edge setting `TABLES`' buffers (`h40`,
`h41`). -/
theorem next_c (X : SiteIx sh K) (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut A = true) {Bc : Cut2} {s : Nat}
    (hBc : CCut sh Bc (X.idx s))
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) A P g st)
    {j : Nat} (hgh : Gh sh B g) (hcom : Com sh B st.data) (hrow : RowF sh B j g st.data) {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + Bc.i)) {p : Nat}
    (hok : edgeOk2 σ A Bc p Sy (dirtyAll sh.fs) = true) (hp7 : 7 ≤ p) (hf : sh.frameOk true Sy = true)
    (hkeep : svKeep σ rowKeep = true)
    (h40 : gOf σ (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8)
    (h41 : gOf σ (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8)
    (hle : B.a.gpow.size ≤ K.x B j s)
    (hT : (∀ q, B.a.reads q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      K.TF B j s (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k B.m0 8 (B.Out sh) (fun _ _ => False) Bc (AtSite sh K B s 1)
      (gOf σ (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have hk : ∀ x ∈ rowKeep, g' x = g x := fun x hx => gOf_svKeep hkeep hx
  have hg22 := hgh.2.2.2.2
  have hTF := hT fun q h => reads_move hpre hS8 hc hA hm hf h
  have hcom' : Com sh B st'.data := com_leaf hpre hc hA hcom hm hf
  have hu : ∀ {o x}, o + 8 ≤ 56 → x = (A.envAt k g st.data).load 5 o 8 →
      (∃ b : BitVec 64, UsizeAt st.data.dmem (off (addrOf gPowTablesLabel) o) b.toNat) →
      UsizeAt st'.data.dmem (off (addrOf gPowTablesLabel) o) x.toNat := by
    rintro o x ho rfl ⟨b, hb⟩
    rw [tables_load hc hg22 hb rfl]
    exact t56_usize hpre hS8 hcom hcom' ho hb
  obtain ⟨b0, hu0, -⟩ := tables_buf hpre hS8 hcom.2.1 (k := 0) (by decide)
  obtain ⟨b1, hu1, -⟩ := tables_buf hpre hS8 hcom.2.1 (k := 1) (by decide)
  have hu40 := hu (by decide) h40 ⟨b0, hu0⟩
  have hu41 := hu (by decide) h41 ⟨b1, hu1⟩
  refine enter_c hpre hS8 hc hBc.1 hBc.2.1 hA hcom hm hpc hok hp7 hf (hk 17 (by decide)) hu40 hu41 (fun q hq => ?_)
    (fun q hq => ?_) (site_of hgh hrow hk hcom' (buf_leaf hpre hc hA hrow.2.2.2.2 hm hf) hTF hle)
  · rw [hBc.2.2.1] at hq
    simp only [siteAl, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    have ta := tables_alias (k := k) hBc.1 (g' := g') (d := st'.data) ((hk 22 (by decide)).trans hg22)
      hu40 hu41 (base_of (by rw [hBc.2.1]; rfl) _ _) (base_of (by rw [hBc.2.1]; rfl) _ _)
    rcases hq with rfl | rfl | rfl
    · exact siteAl_ok hBc.2.1 (X.row90 hTF)
    · exact ta.1
    · exact ta.2
  · rw [hBc.2.2.2] at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_singleton] at hq
      subst hq
      show (g' 26).toNat < 32
      rw [hk 26 (by decide)]
      exact row_lt32 hrow
    · exact bdOf_lt _ _ q hq

end

end

end ProverAsm.Layout.FillJob.Block
