module

public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Copy

/-!
# The memory image's closure: a line's copies

After line `L` of block `t`'s cells (`cM 7`), the copies of the line buffer to the four columns,
column `c` at `dst t L c` (`Copy`):

- `m7_step`: column `0`'s first `memcpy`, of `h = hd t L 0` bytes, to `cR1 0`;
- `r1_step`: from `cR1 c` to the tail `cT c`, through the non-temporal copy `cN c` when `h = 0`;
- `t_step`: the tail's `memcpy`, of `(64 - h) % 64` bytes, to `cR2 c`;
- `r2_step`: from `cR2 c`, `c < 3`, the next column's first `memcpy` (through RBX or RBP), to `cR1 (c + 1)`;
- `r23_step`: from `cR2 3`, the next line's head, or the block's end after its last line.

The facts at the cuts: `CopyG` (the ghosts of column `c`'s copy), `PR1`, `PN`, `PT`, `PR2`.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Witness.X64.Tramp (Copied)

@[expose] public section

/-- `memcpy`'s address, as a ghost holds it. -/
abbrev memcpyW [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! "memcpy").toBitVec

section
variable [Kraken.Labels]

/-- **Column `c`'s copy**: the line's ghosts and its buffer, the word `56` (`43`, `-lo`), the column (`44`),
`64 - h` (`46`), the first boundary (`49`); `h` and the destination in `45`, `47` for column `0`, in `47`,
`48` for the others. -/
structure CopyG (x : Ctx) (t L c : Nat) (g : Nat → BitVec 64) : Prop where
  line : LineG x t L g
  buf : BufG x t L 8 g
  g43 : g 43 = -BitVec.ofNat 64 (lineOff t L)
  g44 : g 44 = x.col c
  g46 : g 46 = BitVec.ofNat 64 (64 - x.hd t L c)
  g49 : g 49 = x.dst t L c + BitVec.ofNat 64 (x.hd t L c)
  z : c = 0 → g 45 = BitVec.ofNat 64 (x.hd t L c) ∧ g 47 = x.dst t L c ∧ g 48 = -x.col c
  s : c ≠ 0 → g 47 = BitVec.ofNat 64 (x.hd t L c) ∧ g 48 = x.dst t L c

/-- **After column `c`'s first `memcpy`** (`cR1 c`). -/
def PR1 (x : Ctx) (t L c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CopyG x t L c g ∧ x.MemAt (hiC t L c (x.hd t L c)) d.dmem ∧ d.df = false

/-- **Column `c`'s non-temporal copy** (`cN c`): the line aligned, region `9` its 64 bytes. -/
def PN (x : Ctx) (t L c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CopyG x t L c g ∧ x.hd t L c = 0 ∧ g 26 = x.dst t L c ∧ g 41 = -BitVec.ofNat 64 (64 * L) ∧
    x.MemAt (hiC t L c 0) d.dmem ∧ d.df = false

/-- **Column `c`'s tail** (`cT c`): `-64 L` in `41` (columns `1`, `2`) or `45` (column `3`). -/
def PT (x : Ctx) (t L c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CopyG x t L c g ∧ (c ≠ 0 → c ≠ 3 → g 41 = -BitVec.ofNat 64 (64 * L)) ∧
    (c = 3 → g 45 = -BitVec.ofNat 64 (64 * L)) ∧ x.MemAt (hiC t L c (pT (x.hd t L c))) d.dmem ∧ d.df = false

/-- The ghosts after column `c`'s tail: `memcpy` and `-lo` for the next column's call, `-64 L` and the
line's end after the last. -/
def R2G (t L c : Nat) (g : Nat → BitVec 64) : Prop :=
  (c = 0 → g 44 = memcpyW ∧ g 45 = -BitVec.ofNat 64 (lineOff t L)) ∧
    (c = 1 ∨ c = 2 → g 45 = memcpyW ∧ g 47 = -BitVec.ofNat 64 (lineOff t L)) ∧
    (c = 3 → g 45 = -BitVec.ofNat 64 (64 * L) ∧ g 47 = BitVec.ofNat 64 (lineOff t L + 64))

/-- **After column `c`'s tail** (`cR2 c`): the column done. -/
def PR2 (x : Ctx) (t L c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LineG x t L g ∧ BufG x t L 8 g ∧ g 43 = -BitVec.ofNat 64 (lineOff t L) ∧ R2G t L c g ∧
    x.MemAt (hiC t L c 64) d.dmem ∧ d.df = false

end

/-! ## Symbolic values -/

section
variable [Kraken.Labels] {env : Env}

theorem ev_add (a b : Sym) : (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_neg (a : Sym) : (Sym.un .neg .W64 a).eval env = -a.eval env := by
  simp only [Sym.eval, UnOp.apply, low_W64, ext_W64]

theorem ev_var (j : Nat) : (Sym.var j).eval env = env.vars j := rfl

theorem ev_lit (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

theorem ev_ptr0 (r : Nat) (o : Nat) : (Sym.ptr r o).eval env = env.base r + BitVec.ofNat 64 o := by
  show env.base r + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

/-- **The tail's start**, `eS`: the line's first byte plus what the first copies did (`pT h`). -/
theorem eval_eS {col : BitVec 64} {lo h : Nat} (hh : h < 64) (hlo : lo + 64 < 2 ^ 64)
    (h44 : env.vars 44 = col) (h38 : env.vars 38 = BitVec.ofNat 64 (lo + 64))
    (h49 : env.vars 49 = col + BitVec.ofNat 64 (lo + h)) : eS.eval env = col + BitVec.ofNat 64 (lo + pT h) := by
  show BinOp.apply .add .W64 (env.vars 49) (BinOp.apply .and .W32 (BinOp.apply .sub .W32
    (BinOp.apply .add .W32 (env.vars 44) (env.vars 38)) (env.vars 49)) (BitVec.ofNat 64 64)) = _
  rw [h44, h38, h49, tailE col _ lo h hh hlo rfl]
  simp only [BinOp.apply, low_W64, ext_W64, pT]
  by_cases h0 : h = 0
  · subst h0; rw [ite_eq_left rfl, ite_eq_left rfl, addr_add]
  · rw [ite_eq_right h0, ite_eq_right h0, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addr_add]; rfl

theorem eval_eS3 {col : BitVec 64} {lo h : Nat} (hh : h < 64) (hlo : lo + 64 < 2 ^ 64)
    (h44 : env.vars 44 = col) (h38 : env.vars 38 = BitVec.ofNat 64 (lo + 64))
    (h49 : env.vars 49 = col + BitVec.ofNat 64 (lo + h)) : eS3.eval env = col + BitVec.ofNat 64 (lo + pT h) := by
  have e : eS3.eval env = eS.eval env := by
    show BinOp.apply .add .W64 (env.vars 49) (BinOp.apply .and .W32 (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (env.vars 44) (env.vars 38))) (env.vars 49))
      (BitVec.ofNat 64 64)) = BinOp.apply .add .W64 (env.vars 49) (BinOp.apply .and .W32 (BinOp.apply .sub .W32
      (BinOp.apply .add .W32 (env.vars 44) (env.vars 38)) (env.vars 49)) (BitVec.ofNat 64 64))
    rw [trunc_add32]
  rw [e]
  exact eval_eS hh hlo h44 h38 h49

end

/-! ## Values of the copies -/

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- Column `c`'s address, read from the columns' addresses (region `6`). -/
theorem col_load (hx : Ok x) {A : Cut2} (h6 : A.rs[6]? = some (23, 32)) {g : Nat → BitVec 64} {d : MachineData}
    (hb : BaseG x g) (hmem : SameOutside x.m0.dmem d.dmem x.Mod) {c : Nat} (hc : c < 4) :
    (colS c).eval (A.envAt k g d) = x.col c := by
  show (A.envAt k g d).load 6 (8 * c) 8 = _
  rw [load_at (n := 32) h6 (by rw [hb.g23]; exact hx.word_in hmem r_cp (o := 8 * c) (by omega) (hx.colW hc)),
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Line `L`'s first boundary of column `c`, `alS c`. -/
theorem al_load (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {A : Cut2} (h6 : A.rs[6]? = some (23, 32))
    {g : Nat → BitVec 64} {d : MachineData} {t L : Nat} (hl : LineG x t L g)
    (hmem : SameOutside x.m0.dmem d.dmem x.Mod) {c : Nat} (hc : c < 4) :
    (alS c).eval (A.envAt k g d) = x.dst t L c + BitVec.ofNat 64 (x.hd t L c) := by
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 ((colS c).eval (A.envAt k g d)) (g 37))
    (BitVec.ofNat 64 18446744073709551552) = _
  rw [col_load hx h6 hl.toBaseG hmem hc, hl.g37]
  exact al_eq _ _ (hx.dst_toNat hcs hl hc).2

omit [Host] in
/-- `h` as the walks compute it: the boundary less the line's first byte. -/
theorem h_eq (D col : BitVec 64) (lo h : Nat) (hD : D = col + BitVec.ofNat 64 lo) :
    D + BitVec.ofNat 64 h + -BitVec.ofNat 64 lo - col = BitVec.ofNat 64 h := by
  rw [hD]
  generalize BitVec.ofNat 64 lo = A
  generalize BitVec.ofNat 64 h = B
  ring

omit [Host] in
theorem lo_split (t L : Nat) :
    -BitVec.ofNat 64 (64 * L) + -BitVec.ofNat 64 (8192 * t) = -BitVec.ofNat 64 (lineOff t L) := by
  rw [lineOff, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8192 * t) = A
  generalize BitVec.ofNat 64 (64 * L) = B
  ring

/-- The frame's base, at a cut. -/
theorem base0 {A : Cut2} (h0 : A.rs[0]? = some (17, 488)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 480 x.Out NoH A P g st) :
    (A.envAt k g st.data).base 0 = x.fr :=
  Env.base_eq (frame_region h0 hA)

/-- RSP at a call from the frame (`ptr 0 0`). -/
theorem rsp_call {A : Cut2} (h0 : A.rs[0]? = some (17, 488)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 480 x.Out NoH A P g st) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) (h : S.reg .rsp = some (.ptr 0 0)) : rspOf d = x.fr := by
  show d.regs.get64 .rsp = _
  rw [hm.regs .rsp _ h]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [base0 h0 hA, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The line buffer's address of column `c` (`ptr 0 (168 + 64 c)`). -/
theorem buf_ptr {A : Cut2} (h0 : A.rs[0]? = some (17, 488)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 480 x.Out NoH A P g st) (c : Nat) :
    (Sym.ptr 0 ((168 + 64 * c : Nat) : Int)).eval (A.envAt k g st.data) = x.buf c := by
  rw [ev_ptr0, base0 h0 hA]; rfl

end

/-! ## From the cells to column `0`'s first copy -/

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
theorem σM7_line : ∀ j ∈ lineKeys, (σM7.lookup j).isNone = true := by decide

omit [Host] in
theorem σM7_buf7 : ∀ c < 4, ∀ i < 7, (σM7.lookup (50 + 8 * c + i)).isNone = true := by decide

omit [Host] in
theorem σM7_buf : ∀ c < 4, σM7.lookup (50 + 8 * c + 7) = some (bufSym c) := by decide

/-- **Line `L`'s cells done**: column `0`'s first `memcpy`, to `cR1 0`. -/
theorem m7_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hS' : x.S' + 480 ≤ x.S) (hcs : x.cl.stop * 1024
    ≤ x.cells)
    {g : Nat → BitVec 64} {st : MachineState} {t L : Nat}
    (hA : At2 k x.m0 480 x.Out NoH (cM 7) (PM x t L 7) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cR1 0) (PR1 x t L 0) g' st') st := by
  obtain ⟨hl, hbuf, -, -, -, -, -, hmem, hdf⟩ := hA.p
  have hbufv := PM_bufv (k := k) hx hA.p
  set env := (cM 7).envAt k g st.data with henv
  have hcol := col_load (k := k) (A := cM 7) (d := st.data) hx rfl hl.toBaseG hmem.1 (c := 0) (by decide)
  have hal := al_load (k := k) (A := cM 7) (d := st.data) hx hcs rfl hl hmem.1 (c := 0) (by decide)
  have hD : x.dst t L 0 = x.col 0 + BitVec.ofNat 64 (lineOff t L) := rfl
  have hhd := hd_lt x t L 0
  have e43 : (Sym.bin .add .W64 (.var 40) (.var 35)).eval env = -BitVec.ofNat 64 (lineOff t L) := by
    rw [ev_add, ev_var, ev_var, show env.vars 40 = g 40 from rfl, show env.vars 35 = g 35 from rfl, hl.g40, hl.g35]
    exact lo_split t L
  have edst : (Sym.bin .add .W64 (colS 0) (.var 36)).eval env = x.dst t L 0 := by
    rw [ev_add, hcol, ev_var, show env.vars 36 = g 36 from rfl, hl.g36]; rfl
  have eh : (Sym.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 40) (.var 35)) (alS 0)) (colS 0)).eval env =
      BitVec.ofNat 64 (x.hd t L 0) := by
    rw [ev_sub, ev_add, e43, hal, hcol, BitVec.add_comm (-_)]
    exact h_eq _ _ _ _ hD
  refine At2.walkR hW.lift hp hA (hW.cMIn hx hA) wM7_leaves ⟨show (Host.addrOf (k + (cM 7).ret)).toBitVec = _ from rfl,
      trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨r1, r2, r3, r4⟩ := wM7_regs
  have hrsp := rsp_call rfl hA hm r4
  have hrdi : reg st1.data .rdi = x.dst t L 0 + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]; exact (hm.regs _ _ r1).trans edst
  have hrsi : reg st1.data .rsi = x.buf 0 + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]; exact (hm.regs _ _ r2).trans (buf_ptr rfl hA 0)
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 (x.hd t L 0) := (hm.regs _ _ r3).trans eh
  have hn : (reg st1.data .rdx).toNat = x.hd t L 0 := by
    rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs1 := leaf_scratch hx rfl hA hm lim_wM7
  have hmem1 : x.MemAt (hiC t L 0 0) st1.data.dmem :=
    (hx.memAt_scratch hmem hs1).congr fun k _ ↦ hiC_zero t L k
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hle := hl.line_le hcs
  have hpre := hx.memcpyPre hcs hl (c := 0) (q := 0) (n := x.hd t L 0) (by decide) (by omega) hk1 hrsp hrdi hrsi hn
  -- The ghosts of column `0`'s copy.
  have hl' : LineG x t L (gOf σM7 env) := hl.keep rfl σM7_line
  have hb7 : BufG x t L 7 (gOf σM7 env) := hbuf.keep rfl σM7_buf7
  have hcg : CopyG x t L 0 (gOf σM7 env) := by
    refine ⟨hl', bufG_succ hb7 (fun c _ i _ ↦ rfl) (fun c hc ↦ ?_), ?_, ?_, ?_, ?_, fun _ ↦ ⟨?_, ?_, ?_⟩,
      fun h ↦ absurd rfl h⟩
    · rw [gOf_some (σM7_buf c hc)]; exact hbufv c hc
    · rw [gOf_some rfl]; exact e43
    · rw [gOf_some rfl]; exact hcol
    · rw [gOf_some rfl]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) ((Sym.bin .sub .W64 (.bin .add .W64 (colS 0) (.var 36))
          (alS 0)).eval env) = _
      rw [ev_sub, edst, hal]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact sub64 _ (by omega)
    · rw [gOf_some rfl]; exact hal
    · rw [gOf_some rfl]; exact eh
    · rw [gOf_some rfl]; exact edst
    · rw [gOf_some rfl, ev_neg]; exact congrArg (- ·) hcol
  have hcol' := hW.copyIn hx hcs hl (c := 0) (q := 0) (n := x.hd t L 0) (by decide) (by omega) hrdi hrsi hn
  refine (hx.memcpyCall hW hS' hA hm hpc rfl eM7.1 lim_wM7 (by decide) rfl rfl rfl rfl rfl rfl rfl hrsp
    (hm.df.trans hdf) hpre hmem1.1 hcol' (fun st2 hm2 ↦ aliasesB_ok rfl
      (by rw [hl'.g22, hl'.g21]; exact (hx.pair_words hm2).1) (by rw [hl'.g22, hl'.g25]; exact (hx.pair_words hm2).2))
    (P' := fun g' d ↦ CopyG x t L 0 g' ∧ CopyDone x t L 0 0 (x.hd t L 0) d.dmem ∧ d.df = false)
    fun st2 hc hs hdf2 ↦ ⟨hcg, ⟨_, hmem1, ?_, ?_⟩, hdf2⟩).monoR fun st2 hB ↦ ⟨_, at2_withP hB ?_⟩
  · rw [hrdi, hrsi, hn] at hc; exact hc
  · rw [hrdi, hn] at hs; exact hs
  · obtain ⟨hcg2, hdone, hdf2⟩ := hB.p
    have := hx.memAt_done (k := k) hcs (by decide) (by omega) rfl base_buf hB hcg2.line hcg2.buf hdone
    rw [Nat.zero_add] at this
    exact ⟨hcg2, this, hdf2⟩

end

/-! ## Ghosts an edge keeps -/

/-- The ghosts of column `c`'s copy. -/
def copyKeys (c : Nat) : List Nat := lineKeys ++ [43, 44, 46, 47, 48, 49] ++ (if c = 0 then [45] else [])

/-- The ghosts of the line buffer. -/
def bufKeys : List Nat := (List.range 4).flatMap fun c ↦ (List.range 8).map fun i ↦ 50 + 8 * c + i

section
variable [Kraken.Labels] {x : Ctx}

omit [Kraken.Labels] in
theorem bufKeys_mem {c i : Nat} (hc : c < 4) (hi : i < 8) : 50 + 8 * c + i ∈ bufKeys :=
  List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

/-- The line's ghosts, the buffer's and `43`, kept by an edge that names none. -/
theorem keepLine {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g) {t L : Nat}
    (h : ∀ j ∈ lineKeys ++ 43 :: bufKeys, (σ.lookup j).isNone = true) (hl : LineG x t L g) (hb : BufG x t L 8 g)
    (h43 : g 43 = -BitVec.ofNat 64 (lineOff t L)) :
    LineG x t L (gOf σ env) ∧ BufG x t L 8 (gOf σ env) ∧ gOf σ env 43 = -BitVec.ofNat 64 (lineOff t L) :=
  ⟨hl.keep henv fun j hj ↦ h j (List.mem_append_left _ hj),
    hb.keep henv fun c hc i hi ↦ h _ (List.mem_append_right _ (List.mem_cons_of_mem _ (bufKeys_mem hc hi))),
    by rw [gOf_keep' henv (h 43 (List.mem_append_right _ List.mem_cons_self))]; exact h43⟩

/-- Column `c`'s copy's ghosts, kept by an edge that names none. -/
theorem CopyG.keep {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g) {t L c : Nat}
    (h : ∀ j ∈ copyKeys c ++ bufKeys, (σ.lookup j).isNone = true) (hc : CopyG x t L c g) :
    CopyG x t L c (gOf σ env) := by
  have k : ∀ j ∈ copyKeys c, gOf σ env j = g j := fun j hj ↦ gOf_keep' henv (h j (List.mem_append_left _ hj))
  have m : ∀ j ∈ [43, 44, 46, 47, 48, 49], j ∈ copyKeys c := fun j hj ↦
    List.mem_append_left _ (List.mem_append_right _ hj)
  obtain ⟨hl, hb, h43⟩ := keepLine henv (fun j hj ↦ h j (by
    rcases List.mem_append.mp hj with hj | hj
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hj))
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact List.mem_append_left _ (m 43 (by simp))
      · exact List.mem_append_right _ hj)) hc.line hc.buf hc.g43
  refine ⟨hl, hb, h43, by rw [k 44 (m 44 (by simp))]; exact hc.g44, by rw [k 46 (m 46 (by simp))]; exact hc.g46,
    by rw [k 49 (m 49 (by simp))]; exact hc.g49, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h45 : 45 ∈ copyKeys c := by subst h0; simp [copyKeys]
    rw [k 45 h45, k 47 (m 47 (by simp)), k 48 (m 48 (by simp))]; exact hc.z h0
  · rw [k 47 (m 47 (by simp)), k 48 (m 48 (by simp))]; exact hc.s h0

end

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- The aliases from the line's head on, at a cut of line `L`. -/
theorem aliasesB_line (hx : Ok x) {B : Cut2} (hrs : B.rs.take 9 = rsB) {g : Nat → BitVec 64} {d : MachineData}
    {t L : Nat} (hl : LineG x t L g) (hm : SameOutside x.m0.dmem d.dmem x.Mod) :
    ∀ q ∈ aliasesB, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
  aliasesB_ok hrs (by rw [hl.g22, hl.g21]; exact (hx.pair_words hm).1) (by
      rw [hl.g22, hl.g25]; exact (hx.pair_words hm).2)

end

/-! ## From the first copy to the tail -/

section
variable [Kraken.Labels]

theorem ntC_holds {env : Env} {h : Nat} (hh : h < 64) (g46 : env.vars 46 = BitVec.ofNat 64 (64 - h)) :
    ntC.eval env = decide (h ≠ 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars 46) (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0) = _
  rw [g46]; exact ntC_eval h hh

omit [Kraken.Labels] in
theorem σR1T_keep : ∀ c < 4, ∀ j ∈ copyKeys c ++ bufKeys, ((σR1T c).lookup j).isNone = true := by decide

omit [Kraken.Labels] in
theorem σR1N_keep : ∀ c < 4, ∀ j ∈ copyKeys c ++ bufKeys ++ rsB.map (·.1), ((σR1Nc c).lookup j).isNone = true := by
  decide

omit [Kraken.Labels] in
theorem σNT_keep : ∀ c < 4, ∀ j ∈ copyKeys c ++ bufKeys ++ [41], ((σNT c).lookup j).isNone = true := by decide

omit [Kraken.Labels] in
theorem rsB_pos : ∀ p ∈ rsB, 0 < p.2 := by decide

end

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- The region `9` of column `c`'s non-temporal copy, the line's 64 bytes: new, born (in the columns). -/
theorem fresh_nt (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {c : Nat} (hc : c < 4) {g : Nat → BitVec 64}
    {st : MachineState} {d : MachineData} {t L : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k x.m0 480 x.Out NoH (cR1 c) P g st) (hl : LineG x t L g) (hk : Kept x.m0.dmem d.dmem)
    {g' : Nat → BitVec 64} (hg : ∀ p ∈ rsB, g' p.1 = g p.1) (h26 : g' 26 = x.dst t L c) :
    Fresh2 x.m0 d x.Out (cN c) g' 9 := by
  have hD := hx.dst_toNat hcs hl hc
  have hle := hl.line_le hcs
  have hcN := hx.col_toNat hc
  intro r hr b n hb
  have hr10 : r < 10 := regions_lt (B := (cN c).toCut) hb
  obtain rfl : r = 9 := by omega
  have e9 : ((cN c).regions g')[9]? = some (x.dst t L c, 64) := by
    show ((cN c).rs[9]?).map (fun p ↦ (g' p.1, p.2)) = _
    rw [show (cN c).rs[9]? = some (26, 64) from rfl]; simp [h26]
  rw [e9] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
  have hin : ∀ i < 64, InColumns x.y.cols x.cells (x.dst t L c + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [dst_add1]; exact (hx.colByte_in hc (by omega)).1
  refine ⟨fun i hi ↦ by rw [dst_add1]; exact hk _ ((hx.colsOut.1 _ (hx.col_mem hc)).1 _ (by omega)),
    by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun h ↦ absurd (List.mem_singleton_self 9) h,
    fun _ i hi ↦ .inl (.inl (hin i hi))⟩
  have hr2 : r2 < 9 := by have := regions_lt (B := (cN c).toCut) hb2; change r2 < 10 at this; omega
  rw [Cut.regions_get, show (cN c).rs[r2]? = rsB[r2]? from List.getElem?_append_left hr2] at hb2
  obtain ⟨⟨j, n'⟩, hj, he⟩ := Option.map_eq_some_iff.mp hb2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hmem : (j, n') ∈ rsB := List.mem_of_getElem? hj
  have hbA : ((cR1 c).regions g)[r2]? = some (g j, n') := by
    rw [Cut.regions_get, show (cR1 c).rs = rsB from rfl, hj]; rfl
  have hout := hA.outer r2 (g j) n' hbA (by simp [cR1, base])
  have hnw := hA.wf.noWrap r2 (g j) n' hbA
  have hpos := rsB_pos _ hmem
  have := apart_of_out (Y := x.col c) (M := 8 * x.cells) (a := g j) (n := n') (F := x.dst t L c) (L := 64)
    hcN hnw hpos (by decide) (by omega) (by omega) fun i hi hr ↦ hout i hi (.inl ⟨_, hx.col_mem hc, hr⟩)
  rw [hg _ hmem]
  unfold Apart
  omega

/-- **The edge to column `c`'s tail**, the line not aligned. -/
theorem r1_tail (hx : Ok x) {c : Nat} (hc : c < 4) {g : Nat → BitVec 64} {st st' : MachineState} {t L : Nat}
    (hA : At2 k x.m0 480 x.Out NoH (cR1 c) (PR1 x t L c) g st) (hm : Match ((cR1 c).envAt k g st.data) (wR1t c)
    st'.data)
    (hpc : st'.pc = Host.addrOf (k + (cT c).i)) (hne : x.hd t L c ≠ 0) :
    At2 k x.m0 480 x.Out NoH (cT c) (PT x t L c) (gOf (σR1T c) ((cR1 c).envAt k g st.data)) st' := by
  obtain ⟨hcg, hmem, hdf⟩ := hA.p
  have hl := hcg.line
  have hmem' := hx.memAt_scratch hmem (leaf_scratch hx rfl hA hm (lim_wR1 hc).1)
  have hcg' : CopyG x t L c (gOf (σR1T c) ((cR1 c).envAt k g st.data)) := hcg.keep rfl (σR1T_keep c hc)
  refine edge (B := cT c) (P' := PT x t L c) (S := wR1t c) (σ := σR1T c) (p := 9) hA hm hpc (eR1T hc)
    (fresh2_none (show (cT c).rs.length = 9 from rfl).le)
    (aliasesB_line hx rfl hcg'.line hmem'.1) (fun q hq ↦ by cases hq) ⟨hcg', fun h0 h3 ↦ ?_, fun h3 ↦ ?_,
      by unfold pT; rw [ite_eq_right hne]; exact hmem', hm.df.trans hdf⟩
  · have e : (σR1T c).lookup 41 = some (.var 40) := by
      rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl <;> rfl
    rw [gOf_some e]; exact hl.g40
  · subst h3; rw [gOf_some rfl]; exact hl.g40

/-- **The edge to column `c`'s non-temporal copy**, the line aligned. -/
theorem r1_nt (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {c : Nat} (hc : c < 4) {g : Nat → BitVec 64}
    {st st' : MachineState} {t L : Nat} (hA : At2 k x.m0 480 x.Out NoH (cR1 c) (PR1 x t L c) g st)
    (hm : Match ((cR1 c).envAt k g st.data) (wR1n c) st'.data) (hpc : st'.pc = Host.addrOf (k + (cN c).i))
    (h0 : x.hd t L c = 0) :
    At2 k x.m0 480 x.Out NoH (cN c) (PN x t L c) (gOf (σR1Nc c) ((cR1 c).envAt k g st.data)) st' := by
  obtain ⟨hcg, hmem, hdf⟩ := hA.p
  have hl := hcg.line
  set env := (cR1 c).envAt k g st.data with henv
  have hmem' := hx.memAt_scratch hmem (leaf_scratch hx rfl hA hm (lim_wR1 hc).2)
  have hcg' : CopyG x t L c (gOf (σR1Nc c) env) :=
    hcg.keep rfl fun j hj ↦ σR1N_keep c hc j (List.mem_append_left _ hj)
  have hD := hx.dst_toNat hcs hl hc
  have hal16 : (x.dst t L c).toNat % 64 = 0 := by unfold Ctx.hd at h0; omega
  have e0 : BitVec.ofNat 64 (x.hd t L c) = 0#64 := by rw [h0]
  have hdst := hcg.g49
  rw [e0, BitVec.add_zero] at hdst
  -- The new ghosts: the region, `-64 L`, the source's offset.
  have g26 : gOf (σR1Nc c) env 26 = x.dst t L c := by
    by_cases hc0 : c = 0
    · subst hc0
      rw [gOf_some rfl, ev_add, ev_var, ev_var]
      obtain ⟨h45, h47, -⟩ := hcg.z rfl
      show g 45 + g 47 = _
      rw [h45, h47, e0, BitVec.zero_add]
    · rw [gOf_some (show (σR1Nc c).lookup 26 = some (.bin .add .W64 (.var 48) (.var 47)) by
        unfold σR1Nc; rw [ite_eq_right hc0]; rfl), ev_add, ev_var, ev_var]
      obtain ⟨h47, h48⟩ := hcg.s hc0
      show g 48 + g 47 = _
      rw [h47, h48, e0, BitVec.add_zero]
  have g41 : gOf (σR1Nc c) env 41 = -BitVec.ofNat 64 (64 * L) := by
    rw [gOf_some (show (σR1Nc c).lookup 41 = some (.var 40) by unfold σR1Nc; split <;> rfl)]; exact hl.g40
  have g4142 : gOf (σR1Nc c) env 41 + gOf (σR1Nc c) env 42 = x.fr + BitVec.ofNat 64 168 := by
    have hbuf : x.buf 0 = x.fr + BitVec.ofNat 64 168 := rfl
    have hsplit : x.dst t L c = x.col c + BitVec.ofNat 64 (8192 * t) + BitVec.ofNat 64 (64 * L) := by
      rw [Ctx.dst, lineOff, BitVec.ofNat_add, BitVec.add_assoc]
    rw [g41]
    by_cases hc0 : c = 0
    · subst hc0
      rw [gOf_some rfl, ev_add, ev_add]
      obtain ⟨-, -, h48⟩ := hcg.z rfl
      show _ + (g 49 + (g 30 + g 48)) = _
      rw [hdst, hl.g30, h48, hbuf, hsplit]
      generalize x.col 0 = C; generalize x.fr = F; generalize BitVec.ofNat 64 (8192 * t) = T
      generalize BitVec.ofNat 64 (64 * L) = M; generalize BitVec.ofNat 64 168 = B
      ring
    · rw [gOf_some (show (σR1Nc c).lookup 42 = some (.bin .add .W64 (.var 30) (.bin .sub .W64 (.var 49) (.var 44))) by
        unfold σR1Nc; rw [ite_eq_right hc0]; rfl), ev_add, ev_sub]
      show _ + (g 30 + (g 49 - g 44)) = _
      rw [hdst, hl.g30, hcg.g44, hbuf, hsplit]
      generalize x.col c = C; generalize x.fr = F; generalize BitVec.ofNat 64 (8192 * t) = T
      generalize BitVec.ofNat 64 (64 * L) = M; generalize BitVec.ofNat 64 168 = B
      ring
  set g' := gOf (σR1Nc c) env with hg'
  have hk' : Kept x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hfr := fresh_nt hx hcs hc hA hl hk' (g' := g') (fun p hp ↦ gOf_keep' rfl
    (σR1N_keep c hc p.1 (List.mem_append_right _ (List.mem_map_of_mem hp)))) g26
  have hb0 : ((cN c).envAt k g' st'.data).base 0 = x.fr := by
    rw [base_of (n := 488) (show (cN c).rs[0]? = some (17, 488) from rfl), hg', gOf_keep' rfl
      (σR1N_keep c hc 17 (List.mem_append_right _ (by decide)))]
    exact hA.fixed.base_eq
  have hb9 : ((cN c).envAt k g' st'.data).base 9 = x.dst t L c := by
    rw [base_of (n := 64) (show (cN c).rs[9]? = some (26, 64) from rfl), g26]
  have hal : ∀ q ∈ (cN c).aliases, q.1.eval ((cN c).envAt k g' st'.data) =
      ((cN c).envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact aliasesB_line hx rfl hcg'.line hmem'.1 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [ev_add, ev_var, ev_var, hb0]
      exact g4142
    · rw [hb9]
      show (ntHi c).eval _ = _ + BitVec.ofInt 64 ((32 : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      by_cases hc0 : c = 0
      · subst hc0
        show g' 47 + (g' 45 + BitVec.ofNat 64 32) = _
        obtain ⟨h45, h47, -⟩ := hcg'.z rfl
        rw [h45, h47, e0, BitVec.zero_add]
      · rw [show ntHi c = .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 48) (.var 47)) by
          unfold ntHi; rw [ite_eq_right hc0]]
        show BitVec.ofNat 64 32 + (g' 48 + g' 47) = _
        obtain ⟨h47, h48⟩ := hcg'.s hc0
        rw [h47, h48, e0, BitVec.add_zero, BitVec.add_comm]
  have hbd : ∀ q ∈ (cN c).bounds, (q.1.eval ((cN c).envAt k g' st'.data)).toNat < q.2 := by
    intro q hq
    rw [show (cN c).bounds = [alignFact 9 32] from rfl, List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .and .W64 (((cN c).envAt k g' st'.data).base 9 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat <
        1
    rw [hb9, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  exact edge (B := cN c) (P' := PN x t L c) (S := wR1n c) (σ := σR1Nc c) (p := 9) hA hm hpc (eR1N hc) hfr hal hbd
    ⟨hcg', h0, g26, g41, by rw [← h0]; exact hmem', hm.df.trans hdf⟩

/-- **From column `c`'s first copy to its tail or its non-temporal copy.** -/
theorem r1_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hcs : x.cl.stop * 1024 ≤ x.cells) {c : Nat}
    (hc : c < 4)
    {g : Nat → BitVec 64} {st : MachineState} {t L : Nat} (hA : At2 k x.m0 480 x.Out NoH (cR1 c) (PR1 x t L c) g st) :
    Eventually tr (fun st' ↦ (∃ g', At2 k x.m0 480 x.Out NoH (cT c) (PT x t L c) g' st') ∨
      ∃ g', At2 k x.m0 480 x.Out NoH (cN c) (PN x t L c) g' st') st := by
  have hz := ntC_holds (env := (cR1 c).envAt k g st.data) (hd_lt x t L c) hA.p.1.g46
  refine At2.walkR hW.lift hp hA (hW.rsIn9 hx hA hA.p.1.line.toBaseG hA.p.1.line.g25 rfl rfl) (wR1_leaves hc)
      ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : ntC.eval ((cR1 c).envAt k g st.data) = true := hcd.1
    rw [hz] at h1
    exact .done _ (.inl ⟨_, r1_tail hx hc hA hm hpc (by simpa using h1)⟩)
  · have h1 : ntC.eval ((cR1 c).envAt k g st.data) = false := hcd.1
    rw [hz] at h1
    exact .done _ (.inr ⟨_, r1_nt hx hcs hc hA hm hpc (by simpa using h1)⟩)

/-- The non-temporal copy's leaf writes the line's 64 bytes, the image's. -/
theorem nt_bytes {c : Nat} (hc : c < 4) {g : Nat → BitVec 64} {st : MachineState} {t L : Nat}
    (hA : At2 k x.m0 480 x.Out NoH (cN c) (PN x t L c) g st) {d : MachineData}
    (hm : Match ((cN c).envAt k g st.data) (wNs c) d) :
    (∀ i < 64, d.dmem.get? (x.col c + BitVec.ofNat 64 (lineOff t L + 0 + i)) =
      some (x.colByte c (lineOff t L + 0 + i))) ∧
    SameOutside st.data.dmem d.dmem (fun a ↦ InRange (x.dst t L c + BitVec.ofNat 64 0) 64 a ∨ scratch x.m0 x.S a) := by
  obtain ⟨hcg, -, g26, -, -, -⟩ := hA.p
  obtain ⟨-, hww, hfw⟩ := wN_writes hc
  have hr9 : ((cN c).envAt k g st.data).regions[9]? = some (x.dst t L c, 64) := by
    show ((cN c).rs[9]?).map (fun p ↦ (g p.1, p.2)) = _
    rw [show (cN c).rs[9]? = some (26, 64) from rfl]; simp [g26]
  have hnw := hA.wf.noWrap 9 _ _ hr9
  refine ⟨fun i hi ↦ ?_, (hm.sameOutside_within hA.wf hww).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ .inl ?_⟩
  · have e := hm.mem 9 _ 64 hr9 i hi
    rw [Nat.add_zero, ← dst_add1, e]
    unfold memByte
    rw [hfw i hi]
    show some (Sym.byteOf (g (50 + 8 * c + i / 8)) (i % 8)) = _
    rw [hcg.buf c hc (i / 8) (by omega), byteOf_sym, Ctx.colByte]
    congr 2
    · congr 1; simp only [cellNo, lineOff]; omega
    · simp only [lineOff]; omega
  · simp only [List.mem_singleton] at hq
    subst hq
    rw [hr9] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [BitVec.add_zero, ProverX64V3Clmul.Runtime.inRange_iff hnw]
    simp only at h1 h2
    omega

/-- **From the non-temporal copy to the tail.** -/
theorem n_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hcs : x.cl.stop * 1024 ≤ x.cells) {c : Nat}
    (hc : c < 4)
    {g : Nat → BitVec 64} {st : MachineState} {t L : Nat} (hA : At2 k x.m0 480 x.Out NoH (cN c) (PN x t L c) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cT c) (PT x t L c) g' st') st := by
  obtain ⟨hcg, h0, g26, g41, hmem, hdf⟩ := hA.p
  have hl := hcg.line
  have hr9 : ((cN c).envAt k g st.data).regions[9]? = some (x.dst t L c, 64) := by
    show ((cN c).rs[9]?).map (fun p ↦ (g p.1, p.2)) = _
    rw [show (cN c).rs[9]? = some (26, 64) from rfl]; simp [g26]
  have hnw := hA.wf.noWrap 9 _ _ hr9
  obtain ⟨hlim9, -, -⟩ := wN_writes hc
  have hin : (cN c).In Rd Wr g := by
    refine hW.rsIn hx hA hl.toBaseG (p := 9) (fun _ hr ↦ List.getElem?_append_left hr) (fun _ hr ↦ roB_lt hr) (fun _ ↦
        hl.g25) fun r hr b m h ↦ ?_
    have hr10 : r < 10 := regions_lt (B := (cN c).toCut) h
    obtain rfl : r = 9 := by omega
    have e : ((cN c).regions g)[9]? = some (g 26, 64) := rfl
    rw [e] at h
    cases h
    refine .inr fun i hi ↦ ?_
    rw [g26, dst_add1]
    exact hW.words _ (hx.line_word hcs hl hc hi)
  refine At2.walkR hW.lift hp hA hin (wN_leaves hc) ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  set env := (cN c).envAt k g st.data with henv
  obtain ⟨hw, hs⟩ := nt_bytes hc hA hm
  have hmem' : x.MemAt (hiC t L c (0 + 64)) st'.data.dmem := hx.memAt_copy hcs hl hc (by omega) hmem hw hs
  have hcg' : CopyG x t L c (gOf (σNT c) env) := hcg.keep rfl fun j hj ↦ σNT_keep c hc j (List.mem_append_left _ hj)
  refine .done _ ⟨_, At2.nextFO (B := cT c) (P' := PT x t L c) (S := wNs c) (σ := σNT c) (p := 9) hA hm hpc (eNT hc).1
      (fresh2_none (show (cT c).rs.length = 9 from rfl).le)
    (aliasesB_line hx rfl hcg'.line hmem'.1) (fun q hq ↦ by cases hq) (fun a ha ↦ ?_)
    ⟨hcg', fun _ _ ↦ ?_, fun h3 ↦ ?_, by unfold pT; rw [ite_eq_left h0]; exact hmem', hm.df.trans hdf⟩⟩
  · rcases ha with ha | ha
    · rcases inLim_append.mp ha with ha | ha
      · exact (covered_cov (H := NoH g) (H' := NoH _) (fun _ _ ↦ rfl) (eNT hc).2 (fun _ h ↦ h) a (.inl ha)).elim
          .inl (fun h ↦ .inr (.inl h))
      · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
        have hq' := List.all_eq_true.mp hlim9 q hq
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
        rw [hq'.1, hr9] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hD := hx.dst_toNat hcs hl hc
        have hle := hl.line_le hcs
        refine .inr (.inr (.inl (.inl ⟨_, hx.col_mem hc, ?_⟩)))
        rw [ProverX64V3Clmul.Runtime.inRange_iff (hx.col_toNat hc)]
        omega
    · exact ha.elim
  · rw [gOf_keep' rfl (σNT_keep c hc 41 (by simp))]; exact g41
  · subst h3; rw [gOf_some rfl]; exact g41

/-! ## The tails and the next column -/

omit [Host] in
theorem σTc_line : ∀ c < 4, ∀ j ∈ lineKeys ++ 43 :: bufKeys, ((σTc c).lookup j).isNone = true := by decide

omit [Host] in
theorem σR2_line : ∀ c < 3, ∀ j ∈ lineKeys ++ 43 :: bufKeys, ((σR2 c).lookup j).isNone = true := by decide

theorem envAt_vars {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (j : Nat) : (A.envAt k g d).vars j = g j := rfl

omit [Host] in
theorem pT_le (h : Nat) : pT h ≤ 64 ∧ 0 < pT h ∨ h ≥ 64 := by unfold pT; split <;> omega

/-- **Column `c`'s tail**: the `memcpy` of the rest, to `cR2 c`. -/
theorem t_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hS' : x.S' + 480 ≤ x.S) (hcs : x.cl.stop * 1024
    ≤ x.cells)
    {c : Nat} (hc : c < 4) {g : Nat → BitVec 64} {st : MachineState} {t L : Nat}
    (hA : At2 k x.m0 480 x.Out NoH (cT c) (PT x t L c) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cR2 c) (PR2 x t L c) g' st') st := by
  obtain ⟨hcg, h41, h45, hmem, hdf⟩ := hA.p
  have hl := hcg.line
  have hhd := hd_lt x t L c
  have hP : pT (x.hd t L c) ≤ 64 ∧ 0 < pT (x.hd t L c) := by
    rcases pT_le (x.hd t L c) with h | h
    · exact h
    · omega
  have hle := hl.line_le hcs
  have hlo : lineOff t L + 64 < 2 ^ 64 := by have := hx.cells_lt; omega
  have h49 : ((cT c).envAt k g st.data).vars 49 = x.col c + BitVec.ofNat 64 (lineOff t L + x.hd t L c) := by
    rw [envAt_vars, hcg.g49, dst_add1]
  have hE : eS.eval ((cT c).envAt k g st.data) = x.dst t L c + BitVec.ofNat 64 (pT (x.hd t L c)) := by
    rw [eval_eS hhd hlo (by rw [envAt_vars]; exact hcg.g44) (by rw [envAt_vars]; exact hl.g38) h49, dst_add1]
  have hE3 : eS3.eval ((cT c).envAt k g st.data) = x.dst t L c + BitVec.ofNat 64 (pT (x.hd t L c)) := by
    rw [eval_eS3 hhd hlo (by rw [envAt_vars]; exact hcg.g44) (by rw [envAt_vars]; exact hl.g38) h49, dst_add1]
  have hsplit : x.dst t L c = x.col c + BitVec.ofNat 64 (8192 * t) + BitVec.ofNat 64 (64 * L) := by
    rw [Ctx.dst, lineOff, BitVec.ofNat_add, BitVec.add_assoc]
  have hbufc : x.buf c = x.buf 0 + BitVec.ofNat 64 (64 * c) := by
    rw [Ctx.buf, Ctx.buf, addr_add]
  have hlo' : BitVec.ofNat 64 (lineOff t L) = BitVec.ofNat 64 (8192 * t) + BitVec.ofNat 64 (64 * L) := by
    rw [lineOff, BitVec.ofNat_add]
  have edst : (tDst c).eval ((cT c).envAt k g st.data) = x.dst t L c + BitVec.ofNat 64 (pT (x.hd t L c)) := by
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
    · simp only [tDst, ev_add, ev_sub, ev_var, envAt_vars]
      rw [hE, hcg.g43, hcg.g44, (hcg.z rfl).2.1, hsplit, hlo']
      generalize BitVec.ofNat 64 (pT _) = Q; generalize x.col 0 = C
      generalize BitVec.ofNat 64 (8192 * t) = T; generalize BitVec.ofNat 64 (64 * L) = M; ring
    all_goals
      simp only [tDst, ev_add, ev_sub, ev_var, envAt_vars]
      first | rw [hE] | rw [hE3]
      rw [hcg.g43, hcg.g44, (hcg.s (by decide)).2, hsplit, hlo']
      generalize BitVec.ofNat 64 (pT _) = Q; generalize x.col _ = C
      generalize BitVec.ofNat 64 (8192 * t) = T; generalize BitVec.ofNat 64 (64 * L) = M; ring
  have esrc : (tSrc c).eval ((cT c).envAt k g st.data) = x.buf c + BitVec.ofNat 64 (pT (x.hd t L c)) := by
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
    · simp only [tSrc, ev_add, ev_var, envAt_vars]
      rw [hE, hl.g40, hl.g30, (hcg.z rfl).2.2, hsplit]
      generalize BitVec.ofNat 64 (pT _) = Q; generalize x.col 0 = C; generalize x.buf 0 = B
      generalize BitVec.ofNat 64 (8192 * t) = T; generalize BitVec.ofNat 64 (64 * L) = M; ring
    · simp only [tSrc, ev_add, ev_sub, ev_var, ev_lit, envAt_vars]
      rw [hE, hl.g30, hcg.g44, h41 (by decide) (by decide), hsplit, hbufc]
      generalize BitVec.ofNat 64 (pT _) = Q; generalize x.col 1 = C; generalize x.buf 0 = B
      generalize BitVec.ofNat 64 (8192 * t) = T; generalize BitVec.ofNat 64 (64 * L) = M
      generalize BitVec.ofNat 64 (64 * 1) = W; ring
    · simp only [tSrc, ev_add, ev_sub, ev_var, ev_lit, envAt_vars]
      rw [hE, hl.g30, hcg.g44, h41 (by decide) (by decide), hsplit, hbufc]
      generalize BitVec.ofNat 64 (pT _) = Q; generalize x.col 2 = C; generalize x.buf 0 = B
      generalize BitVec.ofNat 64 (8192 * t) = T; generalize BitVec.ofNat 64 (64 * L) = M
      generalize BitVec.ofNat 64 (64 * 2) = W; ring
    · simp only [tSrc, ev_add, ev_sub, ev_var, ev_lit, envAt_vars]
      rw [hE3, hl.g30, hcg.g44, h45 rfl, hsplit, hbufc, show 64 * 3 = 192 from rfl]
      generalize BitVec.ofNat 64 (pT _) = Q; generalize x.col 3 = C; generalize x.buf 0 = B
      generalize BitVec.ofNat 64 (8192 * t) = T; generalize BitVec.ofNat 64 (64 * L) = M
      generalize BitVec.ofNat 64 192 = W; ring
  have elen : tLen.eval ((cT c).envAt k g st.data) = BitVec.ofNat 64 (64 - pT (x.hd t L c)) := by
    show BinOp.apply .and .W32 (g 46) (BitVec.ofNat 64 63) = _
    rw [hcg.g46]; exact tLen_eval _ hhd
  refine At2.walkR hW.lift hp hA (hW.rsIn9 hx hA hl.toBaseG hl.g25 rfl rfl) (wT_leaves hc)
      ⟨show (Host.addrOf (k + (cT c).ret)).toBitVec = _ from rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨r1, r2, r3, r4⟩ := wT_regs hc
  have hrsp := rsp_call rfl hA hm r4
  have hrdi : reg st1.data .rdi = x.dst t L c + BitVec.ofNat 64 (pT (x.hd t L c)) := (hm.regs _ _ r1).trans edst
  have hrsi : reg st1.data .rsi = x.buf c + BitVec.ofNat 64 (pT (x.hd t L c)) := (hm.regs _ _ r2).trans esrc
  have hn : (reg st1.data .rdx).toNat = 64 - pT (x.hd t L c) := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ r3, elen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmem1 := hx.memAt_scratch hmem (leaf_scratch hx rfl hA hm (lim_wT hc))
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hpre := hx.memcpyPre hcs hl hc (q := pT (x.hd t L c)) (n := 64 - pT (x.hd t L c)) (by omega) hk1 hrsp hrdi
    hrsi hn
  set env := (cT c).envAt k g st.data with henv
  obtain ⟨hl', hb', h43'⟩ := keepLine (σ := σTc c) (env := env) rfl (σTc_line c hc) hl hcg.buf hcg.g43
  have hR : R2G t L c (gOf (σTc c) env) := by
    refine ⟨fun h0 ↦ ?_, fun h12 ↦ ?_, fun h3 ↦ ?_⟩
    · subst h0
      exact ⟨by rw [gOf_some rfl]; rfl, by rw [gOf_some rfl]; exact hcg.g43⟩
    · have e45 : (σTc c).lookup 45 = some (.label "memcpy") := by rcases h12 with rfl | rfl <;> rfl
      have e47 : (σTc c).lookup 47 = some (.var 43) := by rcases h12 with rfl | rfl <;> rfl
      exact ⟨by rw [gOf_some e45]; rfl, by rw [gOf_some e47]; exact hcg.g43⟩
    · subst h3
      exact ⟨by rw [gOf_keep' rfl (by decide)]; exact h45 rfl, by rw [gOf_some rfl]; exact hl.g38⟩
  have hcol := hW.copyIn hx hcs hl hc (q := pT (x.hd t L c)) (n := 64 - pT (x.hd t L c)) (by omega) hrdi hrsi hn
  refine (hx.memcpyCall (B := cR2 c) (σ := σTc c) (p := 9) hW hS' hA hm hpc rfl (eTc hc).1 (lim_wT hc)
    (show (cR2 c).rs.length = 9 from rfl).le rfl rfl rfl rfl rfl
    (by rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl) rfl hrsp
    (hm.df.trans hdf) hpre hmem1.1 hcol
    (fun st2 hm2 ↦ aliasesB_line hx rfl hl' hm2)
    (P' := fun g' d ↦ (LineG x t L g' ∧ BufG x t L 8 g' ∧ g' 43 = -BitVec.ofNat 64 (lineOff t L) ∧ R2G t L c g') ∧
      CopyDone x t L c (pT (x.hd t L c)) (64 - pT (x.hd t L c)) d.dmem ∧ d.df = false)
    fun st2 hcp hs hdf2 ↦ ⟨⟨hl', hb', h43', hR⟩, ⟨_, hmem1, ?_, ?_⟩, hdf2⟩).monoR fun st2 hB ↦ ⟨_, at2_withP hB ?_⟩
  · rw [hrdi, hrsi, hn] at hcp; exact hcp
  · rw [hrdi, hn] at hs; exact hs
  · obtain ⟨⟨hl2, hb2, h432, hR2⟩, hdone, hdf2⟩ := hB.p
    have := hx.memAt_done (k := k) hcs hc (by omega) rfl base_buf hB hl2 hb2 hdone
    rw [Nat.add_sub_cancel' hP.1] at this
    exact ⟨hl2, hb2, h432, hR2, this, hdf2⟩

/-- **Column `c + 1`'s first `memcpy`**, through RBX or RBP (`memcpy`'s address), to `cR1 (c + 1)`. -/
theorem r2_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hS' : x.S' + 480 ≤ x.S) (hcs : x.cl.stop * 1024
    ≤ x.cells)
    {c : Nat} (hc : c < 3) {g : Nat → BitVec 64} {st : MachineState} {t L : Nat}
    (hA : At2 k x.m0 480 x.Out NoH (cR2 c) (PR2 x t L c) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cR1 (c + 1)) (PR1 x t L (c + 1)) g' st') st := by
  obtain ⟨hl, hb, h43, ⟨hR0, hR12, -⟩, hmem, hdf⟩ := hA.p
  have hc1 : c + 1 < 4 := by omega
  have hhd := hd_lt x t L (c + 1)
  have hle := hl.line_le hcs
  have hcol := col_load (k := k) (A := cR2 c) (d := st.data) hx rfl hl.toBaseG hmem.1 hc1
  have hal := al_load (k := k) (A := cR2 c) (d := st.data) hx hcs rfl hl hmem.1 hc1
  have hD : x.dst t L (c + 1) = x.col (c + 1) + BitVec.ofNat 64 (lineOff t L) := rfl
  -- The target, `-lo`: in RBX and RBP after column `0`, in RBP and R13 after the others.
  have hv : g (if c = 0 then 45 else 47) = -BitVec.ofNat 64 (lineOff t L) := by
    by_cases h0 : c = 0
    · rw [ite_eq_left h0]; exact (hR0 h0).2
    · rw [ite_eq_right h0]; exact (hR12 (by omega)).2
  have ht : g (tgtG c) = memcpyW := by
    unfold tgtG
    by_cases h0 : c = 0
    · rw [ite_eq_left h0]; exact (hR0 h0).1
    · rw [ite_eq_right h0]; exact (hR12 (by omega)).1
  have edst : (Sym.bin .add .W64 (colS (c + 1)) (.var 36)).eval ((cR2 c).envAt k g st.data) = x.dst t L (c + 1) := by
    rw [ev_add, hcol, ev_var, envAt_vars, hl.g36]; rfl
  have eh : (hSym (c + 1) (.var (if c = 0 then 45 else 47))).eval ((cR2 c).envAt k g st.data) =
      BitVec.ofNat 64 (x.hd t L (c + 1)) := by
    rw [hSym, ev_sub, ev_add, hal, hcol, ev_var, envAt_vars, hv]
    exact h_eq _ _ _ _ hD
  refine At2.walkR hW.lift hp hA (hW.rsIn9 hx hA hl.toBaseG hl.g25 rfl rfl) (wR2_leaves hc)
      ⟨show (Host.addrOf (k + (cR2 c).ret)).toBitVec = _ from rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hpc' : Stop.Ok ((cR2 c).envAt k g st.data) k st1 (.call "memcpy" (r1At (c + 1))) :=
    ⟨hpc.1.trans (by rw [ev_var, envAt_vars, ht]; rfl), hpc.2⟩
  obtain ⟨r1, r2, r3, r4⟩ := wR2_regs hc
  rw [show 232 + 64 * c = 168 + 64 * (c + 1) by omega] at r2
  have hrsp := rsp_call rfl hA hm r4
  have hrdi : reg st1.data .rdi = x.dst t L (c + 1) + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]; exact (hm.regs _ _ r1).trans edst
  have hrsi : reg st1.data .rsi = x.buf (c + 1) + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]; exact (hm.regs _ _ r2).trans (buf_ptr rfl hA (c + 1))
  have hn : (reg st1.data .rdx).toNat = x.hd t L (c + 1) := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ r3, eh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmem0 : x.MemAt (hiC t L (c + 1) 0) st.data.dmem := hmem.congr fun k _ ↦ hiC_next t L c k
  have hmem1 := hx.memAt_scratch hmem0 (leaf_scratch hx rfl hA hm (lim_wR2 hc))
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hpre := hx.memcpyPre hcs hl hc1 (q := 0) (n := x.hd t L (c + 1)) (by omega) hk1 hrsp hrdi hrsi hn
  set env := (cR2 c).envAt k g st.data with henv
  obtain ⟨hl', hb', h43'⟩ := keepLine (σ := σR2 c) (env := env) rfl (σR2_line c hc) hl hb h43
  have hcg : CopyG x t L (c + 1) (gOf (σR2 c) env) := by
    refine ⟨hl', hb', h43', ?_, ?_, ?_, fun h ↦ absurd h (by omega), fun _ ↦ ⟨?_, ?_⟩⟩
    · rw [gOf_some (by unfold σR2; rfl)]; exact hcol
    · rw [gOf_some (by unfold σR2; rfl)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64)
        ((Sym.bin .sub .W64 (.bin .add .W64 (colS (c + 1)) (.var 36)) (alS (c + 1))).eval env) = _
      rw [ev_sub, edst, hal]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact sub64 _ (by omega)
    · rw [gOf_some (by unfold σR2; rfl)]; exact hal
    · rw [gOf_some (by unfold σR2; rfl)]; exact eh
    · rw [gOf_some (by unfold σR2; rfl)]; exact edst
  have hcol' := hW.copyIn hx hcs hl hc1 (q := 0) (n := x.hd t L (c + 1)) (by omega) hrdi hrsi hn
  refine (hx.memcpyCall (B := cR1 (c + 1)) (σ := σR2 c) (p := 9) hW hS' hA hm hpc' rfl (eR2c hc).1 (lim_wR2 hc)
    (show (cR1 (c + 1)).rs.length = 9 from rfl).le rfl rfl rfl rfl rfl (by unfold σR2; rfl) rfl hrsp (hm.df.trans hdf)
    hpre hmem1.1
    hcol' (fun st2 hm2 ↦ aliasesB_line hx rfl hl' hm2)
    (P' := fun g' d ↦ CopyG x t L (c + 1) g' ∧ CopyDone x t L (c + 1) 0 (x.hd t L (c + 1)) d.dmem ∧ d.df = false)
    fun st2 hcp hs hdf2 ↦ ⟨hcg, ⟨_, hmem1, ?_, ?_⟩, hdf2⟩).monoR fun st2 hB ↦ ⟨_, at2_withP hB ?_⟩
  · rw [hrdi, hrsi, hn] at hcp; exact hcp
  · rw [hrdi, hn] at hs; exact hs
  · obtain ⟨hcg2, hdone, hdf2⟩ := hB.p
    have := hx.memAt_done (k := k) hcs hc1 (by omega) rfl base_buf hB hcg2.line hcg2.buf hdone
    rw [Nat.zero_add] at this
    exact ⟨hcg2, this, hdf2⟩

omit [Host] in
/-- The line's end test: RBP less `64` is `-8192` after the block's last line. -/
theorem lastC_eval : ∀ L < 128, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552)
    (-BitVec.ofNat 64 (64 * L))) (BitVec.ofNat 64 18446744073709543424) = decide (L + 1 = 128) := by decide

/-- **After the line's last column**: the next line's head, or the block's end. -/
theorem r23_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) {g : Nat → BitVec 64} {st : MachineState}
    {t L : Nat}
    (hA : At2 k x.m0 480 x.Out NoH (cR2 3) (PR2 x t L 3) g st) :
    Eventually tr (fun st' ↦ (L + 1 < 128 ∧ ∃ g', At2 k x.m0 480 x.Out NoH cLH (PLH x t (L + 1)) g' st') ∨
      (L + 1 = 128 ∧ ∃ g', At2 k x.m0 480 x.Out NoH c38 (P38 x t) g' st')) st := by
  obtain ⟨hl, -, -, ⟨-, -, h3⟩, hmem, hdf⟩ := hA.p
  obtain ⟨h45, h47⟩ := h3 rfl
  have hz : lastC.eval ((cR2 3).envAt k g st.data) = decide (L + 1 = 128) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552) (g 45))
      (BitVec.ofNat 64 18446744073709543424) = _
    rw [h45]; exact lastC_eval L hl.hL
  have hmemE : x.MemAt (fun _ ↦ lineOff t (L + 1)) st.data.dmem := hmem.congr fun k hk ↦ hiC_end t L k hk
  refine At2.walkR hW.lift hp hA (hW.rsIn9 hx hA hl.toBaseG hl.g25 rfl rfl) wR2_3_leaves ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : lastC.eval ((cR2 3).envAt k g st.data) = true := hcd.1
    rw [hz] at h1
    have hlast : L + 1 = 128 := by simpa using h1
    have hmem' := hx.memAt_scratch hmemE (leaf_scratch hx rfl hA hm lim_wR2_3)
    refine .done _ (.inr ⟨hlast, _, edge (B := c38) (P' := P38 x t) (S := wR2_3.S0) (σ := []) (p := 9) hA hm hpc eR2338
      (fresh2_none (show c38.rs.length = 9 from rfl).le) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      ⟨hl.toBlockG.keep rfl (by decide), by rw [gOf_keep' rfl (by decide)]; exact hl.g25, hmem'.congr fun _ _ ↦ by
          simp only [lineOff]; omega, hm.df.trans hdf⟩⟩)
  · have h1 : lastC.eval ((cR2 3).envAt k g st.data) = false := hcd.1
    rw [hz] at h1
    have hnext : L + 1 < 128 := by have := hl.hL; simp at h1; omega
    set env := (cR2 3).envAt k g st.data with henv
    have l64 : ∀ j (v : Nat), g j = BitVec.ofNat 64 v →
        (Sym.bin .add .W64 (.lit 64) (.var j)).eval env = BitVec.ofNat 64 (v + 64) := fun j v h ↦ by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g j) = _
      rw [(add_lit (g j) 64).1, h, ← BitVec.ofNat_add]
    have hline : LineG x t (L + 1) (gOf σR23LH env) := by
      refine ⟨hl.toBlockG.keep rfl (by decide), hnext, by rw [gOf_keep' rfl (by decide)]; exact hl.g25,
        by rw [gOf_keep' rfl (by decide)]; exact hl.g29, ?_, ?_, ?_, ?_, ?_⟩
      · rw [gOf_some rfl, l64 36 _ hl.g36]; congr 1
      · rw [gOf_some rfl, l64 37 _ hl.g37]; congr 1
      · rw [gOf_some rfl, l64 47 _ h47]; congr 1
      · rw [gOf_some rfl]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 39) = _
        rw [(add_lit (g 39) 8).1, hl.g39, ← BitVec.ofNat_add]; congr 1
      · rw [gOf_some rfl]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552) (g 45) = _
        rw [(add_lit (g 45) _).1, h45, lit_m64, neg_step, ← BitVec.ofNat_add]; congr 2
    exact .done _ (.inl ⟨hnext, _, toLH hx rfl hA hm hpc (σ := σR23LH) (p := 9) (by omega) eR23LH rfl lim_wR2_3
      hmemE hdf hline⟩)

end

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
