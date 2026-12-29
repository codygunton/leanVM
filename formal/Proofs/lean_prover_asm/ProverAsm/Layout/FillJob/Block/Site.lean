module

public import ProverAsm.Layout.FillJob.Block.Cut
public import ProverAsm.Layout.FillJob.Block.Ghosts
public import ProverAsm.Layout.FillJob.Block.Reduce
public import ProverAsm.Layout.FillJob.Lookups
public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# The fills' block closures: a `g_at` site

Each `FillCtx::g_at x` the block closures inline is a site: `gpow[x]` if `x` is below `gpow`'s length, else from
`g_pow`'s `TABLES`: the `Once` word read (`0`, `TABLES` being built, so that `OnceLock::initialize` is not called),
then `TABLES[0][x]` for `x < 2^16`, else `clmul(TABLES[0][x mod 2^16], TABLES[1][x / 2^16])` reduced inline. A table's
sites (`Sites`) give
each row's facts before a site (`TF`, the table's own) and the site's index (`x`); every site's cuts carry
`AtSite`: the row's facts, the table's, then per phase (`PhaseF`): at the `gpow[x]` load (`0`) `gpow`'s buffer (ghost
42) and, but at the last site, length (43) above `x`; past it `gpow` at most `x`; after `clmul`
(`3`) the product's words (44, 45); at the `TABLES[0][x]` load (`4`) `x < 2^16` (50).

What every site's steps share:

- `fresh_tables`, `enter_c`: a leaf past the `Once` word, `TABLES`' two buffers new regions;
- `enter_g`: a leaf at `gpow[x]`'s load, the word a new region of bytes the claims read;
- `rC_val`: after `clmul`'s return, the walk's reduction of the product is the site's value.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)

@[expose] public section

theorem ofInt_zero : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl

/-- `8 x`, as `x * 8`. -/
theorem mul8_eq (x : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

/-- Two `usize`s at one address are one. -/
theorem usize_unique {d : DataMem} {a : BitVec 64} {x y : BitVec 64} (hx : UsizeAt d a x.toNat)
    (hy : UsizeAt d a y.toNat) : x = y :=
  BitVec.eq_of_toNat_eq ((wordOf_usizeAt hx).symm.trans (wordOf_usizeAt hy))

theorem mul64' (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply]

/-- The product of `TABLES`' words for index `x`. -/
abbrev prodOf (x : Nat) : BitVec 64 × BitVec 64 :=
  NativeRustcVm.Field.clmul (kWord (LeanVM.Parameters.g ^ (x % 2 ^ 16)))
    (kWord (LeanVM.Parameters.g ^ (2 ^ 16 * (x / 2 ^ 16))))

section
variable [Kraken.Labels] (B : Blk)

/-- **A site's phase's facts**, index `xv`: at `gpow[x]`'s load (`0`) `gpow`'s buffer and, but at the last site,
length above the index; past it `gpow` at most the index; after `clmul` (`3`) the product's words,
at `TABLES[0][x]`'s load (`4`) the index below `2^16`. -/
def PhaseF (xv : Nat) (last : Bool) (ph : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  match ph with
  | 0 => xv < B.a.gpow.size ∧ (last = false → (g 43).toNat = B.a.gpow.size) ∧ KsAt d.dmem (g 42) B.a.gpow.toList
  | 3 => B.a.gpow.size ≤ xv ∧ g 44 = (prodOf xv).1 ∧ g 45 = (prodOf xv).2
  | 4 => B.a.gpow.size ≤ xv ∧ g 50 = BitVec.ofNat 64 xv ∧ xv < 2 ^ 16
  | _ => B.a.gpow.size ≤ xv

end

/-- **A table's sites**: the row's facts before site `s` (`TF B j s`), site `s`'s index of row `j` (`x B j s`), the
last site, and the ghosts `TF` reads (`keep`), which `TF` survives an edge keeping, with the bytes the claims read. -/
structure Sites where
  TF : Blk → Nat → Nat → (Nat → BitVec 64) → MachineData → Prop
  x : Blk → Nat → Nat → Nat
  last : Nat
  keep : List Nat
  move : ∀ {B : Blk} {j s : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}, TF B j s g d →
    (∀ x ∈ keep, g' x = g x) → (∀ q, B.a.reads q → d'.dmem.get? q = d.dmem.get? q) → TF B j s g' d'

/-- The ghosts every site's facts read besides the table's: the regions' bases, `j`, `32 t`, the count. -/
def rowKeep : List Nat := [17, 18, 19, 20, 21, 22, 26, 27, 36]

section
variable [Kraken.Labels] (sh : Shape) (K : Sites) (B : Blk)

/-- **The facts at site `s`'s phase `ph`** (row `j`). -/
def AtSite (s ph : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh sh B g ∧ Com sh B d ∧ ∃ j, RowF sh B j g d ∧ K.TF B j s g d ∧ PhaseF B (K.x B j s) (s == K.last) ph g d

end

section
variable [Kraken.Labels] {sh : Shape} {K : Sites} {B : Blk}

/-- **The site's value after `clmul`**: the walk's reduction of the product's words (ghosts 44, 45) is
`kWord (g_at x)`. -/
theorem rC_val {xv : Nat} {last : Bool} {g : Nat → BitVec 64} {d : MachineData} (h : PhaseF B xv last 3 g d)
    (env : Env) (h44 : env.vars 44 = g 44) (h45 : env.vars 45 = g 45) :
    (Block.redS (.var 44) (.var 45)).eval env = kWord ((B.a.ctx sh.kind).gAt xv) := by
  obtain ⟨hle, e44, e45⟩ := h
  rw [Block.redS_eval]
  show reduceTail (env.vars 44) (env.vars 45) = _
  rw [h44, h45, e44, e45, reduceTail_clmul, gAt_of_le _ hle, kWord_gPow_split xv]

end

/-! ## `TABLES`' indices -/

/-- Site index `e`'s `TABLES` indices: `x mod 2^16` and `x / 2^16`, as the walks compute them. -/
def bdOf (e : Sym) : List (Sym × Nat) :=
  [(.un (.zext .W16) .W32 e, 65536), (.bin .shr .W32 (.un .trunc .W32 e) (.lit 16), 65536)]

/-- **A site's `TABLES` indices are below `2^16`.** -/
theorem bdOf_lt [Kraken.Labels] (env : Env) (e : Sym) : ∀ q ∈ bdOf e, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [bdOf, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (UnOp.apply (.zext .W16) .W32 (e.eval env)).toNat < 65536
    simp [UnOp.apply, ext, low, Width.bits]
    omega
  · show (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (e.eval env)) (BitVec.ofNat 64 16)).toNat < 65536
    simp [BinOp.apply, UnOp.apply, ext, low, shiftCount, shiftMask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

section
variable [Host] {sh : Shape} {k : Nat} {B : Blk} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {Sy : SState} {st' : MachineState} {σ : List (Nat × Sym)}

/-- `TABLES`' 56 bytes are region 5 of a cut of the shape. -/
theorem region5 (hc : sh.IsCut A = true) (h22 : g 22 = addrOf gPowTablesLabel) (d : MachineData) :
    (A.envAt k g d).regions[5]? = some (addrOf gPowTablesLabel, 56) := by
  show (A.regions g)[5]? = _
  rw [Cut.regions_get, isCut_rs hc (by decide), ← h22]
  rfl

/-- **A `usize` of `TABLES`' 56 bytes** at one point of the block is it at every point. -/
theorem t56_usize (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {d d' : MachineData} (hd : Com sh B d) (hd' : Com sh B d')
    {o v : Nat} (ho : o + 8 ≤ 56) (h : UsizeAt d.dmem (off (addrOf gPowTablesLabel) o) v) :
    UsizeAt d'.dmem (off (addrOf gPowTablesLabel) o) v :=
  usizeAt_agree h fun i hi => by
    have hT : FillReads sh.kind B.y B.a (off (addrOf gPowTablesLabel) o + BitVec.ofNat 64 i) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact fillReads_of_T56 (inRange_off _ (by omega))
    exact (hd'.2.1.reads hpre hS8 (.inl hT)).trans (hd.2.1.reads hpre hS8 (.inl hT)).symm

/-- `TABLES`' tables have `2^16` words. -/
theorem tables_len (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {d : MachineData} (hd : BlockMem B.S sh.frameSize B.m0 d.dmem)
    {t : Nat} (ht : t < 2) : UsizeAt d.dmem (off (addrOf gPowTablesLabel) (24 * t + 16)) (2 ^ 16) := by
  obtain ⟨hmem, hb, -⟩ : FillTables sh.kind B.y B.a B.tb B.m0.dmem := hpre.2.1.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, h3 | ⟨-, hbs⟩⟩ := hmem
  · exact absurd (h3.2.symm.trans hb) (by decide)
  obtain ⟨buf, cap, -, -, hl, -⟩ := hbs t ht
  exact usizeAt_agree hl fun i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact BlockMem.reads hpre hS8 hd (.inl (fillReads_of_T56 (inRange_off _ (by omega))))

/-- **The regions a `TABLES` cut adds**: its two buffers (regions 7 and 8). -/
theorem fresh_tables (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Bc : Cut2} (hc' : sh.IsCut Bc = true) {n : Nat}
    (hrs : Bc.rs = baseRs sh.fs sh.sz ++ [(23, n), (40, 524288), (41, 524288)]) {g' : Nat → BitVec 64} {d : MachineData}
    (hcom : Com sh B d) (h17 : g' 17 = Fragment.fragBase B.m0)
    (h40 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 8) (g' 40).toNat)
    (h41 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 32) (g' 41).toNat) :
    Fresh2 B.m0 d (B.Out sh) Bc g' 7 := by
  have key : ∀ (kk : Nat) (_ : kk < 2) (x : BitVec 64),
      UsizeAt d.dmem (off (addrOf gPowTablesLabel) (24 * kk + 8)) x.toNat →
      Mapped d.dmem x 524288 ∧ NoWrap x 524288 ∧ Apart x 524288 (g' 17) sh.fs ∧
        ∀ i < 524288, InRegions B.tb (x + BitVec.ofNat 64 i) := by
    intro kk hk x hx
    obtain ⟨buf, hu, hmap, hnw, -, hf, hin⟩ := tables_buf hpre hS8 hcom.2.1 hk
    obtain rfl : x = buf := usize_unique hx hu
    rw [h17]
    exact ⟨hmap, hnw, hf, hin⟩
  intro r hr b m hb
  have hlt : r < Bc.rs.length := regions_lt (B := Bc.toCut) hb
  have hro' : r ∈ Bc.ro := Classical.byContradiction fun h => by
    have := isCut_ro hc' hlt h
    omega
  obtain ⟨hmap, hnw, hap, hin⟩ : Mapped d.dmem b m ∧ NoWrap b m ∧ Apart b m (g' 17) sh.fs ∧
      ∀ i < m, InRegions B.tb (b + BitVec.ofNat 64 i) := by
    rw [hrs] at hlt
    simp only [baseRs, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlt
    rw [Cut.regions_get, hrs] at hb
    rcases (by omega : r = 7 ∨ r = 8) with rfl | rfl
    · have hb' : (some (g' 40, 524288) : Option (BitVec 64 × Nat)) = some (b, m) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact key 0 (by decide) _ h40
    · have hb' : (some (g' 41, 524288) : Option (BitVec 64 × Nat)) = some (b, m) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact key 1 (by decide) _ h41
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ i hi => not_outB.mpr (.inr (.inr (.inl (hin i hi)))),
    fun h => absurd h (by rw [isCut_born hc']; exact List.not_mem_nil)⟩
  obtain rfl := isCut_ro hc' (regions_lt (B := Bc.toCut) hb2) (hro2.resolve_left (not_not.mpr hro'))
  rw [Cut.regions_get, isCut_rs hc' (by decide)] at hb2
  have hb2' : (some (g' 17, sh.fs) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
  rw [Option.some.injEq, Prod.mk.injEq] at hb2'
  obtain ⟨rfl, rfl⟩ := hb2'
  exact hap

/-- **`TABLES`' buffers' words in `TABLES`' 56 bytes**, at a cut of the shape: region 5's words at `8` and `32`. -/
theorem tables_load (hc : sh.IsCut A = true) (h22 : g 22 = addrOf gPowTablesLabel) {d : MachineData} {b : BitVec 64}
    {o : Nat} (hu : UsizeAt d.dmem (off (addrOf gPowTablesLabel) o) b.toNat) (hmem : (A.envAt k g d).mem0 = d.dmem) :
    (A.envAt k g d).load 5 o 8 = b := by
  have hr5 := region5 (k := k) hc h22 d
  rw [ProverAsm.Bus.X64.Coarsen.load_usize hr5 (by rw [hmem]; exact hu), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A leaf past the `Once` word** `Bc`: `TABLES`' buffers new regions 7 and 8. -/
theorem enter_c (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut A = true) {Bc : Cut2} (hc' : sh.IsCut Bc = true)
    {n : Nat} (hrs : Bc.rs = baseRs sh.fs sh.sz ++ [(23, n), (40, 524288), (41, 524288)])
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) A P g st)
    (hcom : Com sh B st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + Bc.i)) {p : Nat} (hok : edgeOk2 σ A Bc p Sy (dirtyAll sh.fs) = true)
    (hp7 : 7 ≤ p) {buf : Bool} (hf : sh.frameOk buf Sy = true)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17)
    (h40 : UsizeAt st'.data.dmem (off (addrOf gPowTablesLabel) 8) (gOf σ (A.envAt k g st.data) 40).toNat)
    (h41 : UsizeAt st'.data.dmem (off (addrOf gPowTablesLabel) 32) (gOf σ (A.envAt k g st.data) 41).toNat)
    (hal : ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ Bc.bounds, (q.1.eval (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k B.m0 8 (B.Out sh) (fun _ _ => False) Bc P' (gOf σ (A.envAt k g st.data)) st' :=
  hA.next (B := Bc) hm hpc hok
    (fun r hr => fresh_tables hpre hS8 hc' hrs (com_leaf hpre hc hA hcom hm hf) (h17.trans (base17 hA)) h40 h41 r
      (by omega))
    hal hbd (fun a h => dirty_cov (H := fun _ _ => False) hc hc' h17 (fun q hq => hq) a h fun _ h => h) hP

/-- **`TABLES`' buffers' aliases** at a `TABLES` cut: regions 7 and 8 are its words at `8`, `32`. -/
theorem tables_alias {Bc : Cut2} (hc' : sh.IsCut Bc = true) {g' : Nat → BitVec 64} {d : MachineData}
    (h22 : g' 22 = addrOf gPowTablesLabel)
    (h40 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 8) (g' 40).toNat)
    (h41 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 32) (g' 41).toNat)
    (h7 : (Bc.envAt k g' d).base 7 = g' 40) (h8 : (Bc.envAt k g' d).base 8 = g' 41) :
    (Sym.load 5 8 8).eval (Bc.envAt k g' d) = (Bc.envAt k g' d).base 7 + BitVec.ofInt 64 0 ∧
      (Sym.load 5 32 8).eval (Bc.envAt k g' d) = (Bc.envAt k g' d).base 8 + BitVec.ofInt 64 0 := by
  rw [ofInt_zero, BitVec.add_zero, BitVec.add_zero, h7, h8]
  exact ⟨tables_load hc' h22 h40 rfl, tables_load hc' h22 h41 rfl⟩

/-- **A leaf at `gpow[x]`'s load** `Bc` (the word a new region 7 of bytes the claims read), `x` below `gpow`'s
length. -/
theorem enter_g (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut A = true) {Bc : Cut2} (hc' : sh.IsCut Bc = true)
    {n : Nat} (hrs : Bc.rs = baseRs sh.fs sh.sz ++ [(23, n), (39, 8)]) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (B.Out sh) (fun _ _ => False) A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + Bc.i)) (hok : edgeOk2 σ A Bc 7 Sy (dirtyAll sh.fs) = true)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17)
    {x : Nat} {gb : BitVec 64}
    (h39 : gOf σ (A.envAt k g st.data) 39 = gb + BitVec.ofNat 64 x * BitVec.ofNat 64 8)
    (hlt : x < B.a.gpow.size) (hnwG : NoWrap gb (8 * B.a.gpow.size))
    (hrG : ∀ i < 8 * B.a.gpow.size, B.a.reads (gb + BitVec.ofNat 64 i))
    (hal : ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ Bc.bounds, (q.1.eval (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k B.m0 8 (B.Out sh) (fun _ _ => False) Bc P'
      (gOf σ (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have a39 : g' 39 = off gb (8 * x) := by rw [h39, mul8_eq]
  have hnw : NoWrap (off gb (8 * x)) 8 := by
    unfold NoWrap at hnwG ⊢
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrd : ∀ b m, (Bc.regions g')[7]? = some (b, m) → 0 < m ∧ NoWrap b m ∧
      ∀ i < m, InRegions (fillEnvRegions sh.kind B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i) := by
    intro b m hb
    rw [Cut.regions_get, hrs] at hb
    have hb' : (some (g' 39, 8) : Option (BitVec 64 × Nat)) = some (b, m) := hb
    rw [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [a39]
    refine ⟨by decide, hnw, fun i hi => .inr ?_⟩
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hrG _ (by omega)
  exact hA.next (B := Bc) hm hpc hok
    (fresh_reads hpre hS8 hc' hk (by decide) (by rw [hrs]; rfl) (h17.trans (base17 hA)) hrd) hal hbd
    (fun a h => dirty_cov (H := fun _ _ => False) hc hc' h17 (fun q hq => hq) a h fun _ h => h) hP

end

end

end ProverAsm.Layout.FillJob.Block
