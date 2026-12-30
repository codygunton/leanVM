module

public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Kit

/-!
# The memory image's closure: the claim's blocks

The steps of the claim's loop over its blocks, between the cuts `c50` (a block's head), `c61` (its
page in the pages' buffer), `cLH` (a line's head, `Line`), `c38` (a block's end) and `c519` (the
epilogue):

- `entry_step`: from the entry, the claim nonempty, block `start`'s head;
- `head_step`: from block `t`'s head, its first line's head, through `c61` when its page exists;
- `end_step`: from block `t`'s end, block `t + 1`'s head, or the epilogue after the last block;
- `exit_step`: the epilogue returns.

The facts at the cuts: `P50`, `P61`, `PLH`, `P38`, `P519`.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Witness.Columns (Memory Cell cellIn cellValues pageLog)

@[expose] public section

section
variable [Kraken.Labels]

/-- **Block `t`'s head**. -/
def P50 (x : Ctx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlockG x t g ∧ x.MemAt (fun _ ↦ lineOff t 0) d.dmem ∧ d.df = false

/-- **Block `t`'s page in the pages' buffer** (it exists): its index (`41`), `1024 t` (`42`), its slot
(`26`). -/
def P61 (x : Ctx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlockG x t g ∧ t / 64 < x.mem.pages.size ∧ g 41 = BitVec.ofNat 64 (t / 64) ∧
    g 42 = BitVec.ofNat 64 (t * 1024) ∧ g 26 = x.y.pb + BitVec.ofNat 64 (8 * (t / 64)) ∧
    x.MemAt (fun _ ↦ lineOff t 0) d.dmem ∧ d.df = false

/-- **Line `L` of block `t`'s head**. -/
def PLH (x : Ctx) (t L : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LineG x t L g ∧ x.MemAt (fun _ ↦ lineOff t L) d.dmem ∧ d.df = false

/-- **Block `t`'s end**. -/
def P38 (x : Ctx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlockG x t g ∧ g 25 = x.y.gp ∧ x.MemAt (fun _ ↦ lineOff (t + 1) 0) d.dmem ∧ d.df = false

/-- **The epilogue**: the claim's blocks written. -/
def P519 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ x.MemAt (fun _ ↦ lineOff x.cl.stop 0) d.dmem ∧ d.df = false

end

section
variable [Kraken.Labels] {x : Ctx}

/-- The claim's blocks fit in `64`-bit offsets: `8192` bytes of a column a block. -/
theorem Ok.stop_le (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) : x.cl.stop * 8192 ≤ 2 ^ 64 := by
  have e : x.cl.stop * 8192 = 8 * (x.cl.stop * 1024) := by omega
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left 8 hcs) hx.cells_le

end

/-! ## The entry -/

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

theorem entry_vars {g : Nat → BitVec 64} {d : MachineData} (j : Nat) : (entry.envAt k g d).vars j = g j := rfl

theorem gE_reg (m : MachineData) (r : Reg64) : gE m r.idx = reg m r := by
  show entryG _ _ _ r.idx = _
  rw [entryG_low (by cases r <;> decide)]; exact fixedG_reg m 480 r

/-- The entry's region `1`, the environment. -/
theorem entry_base1 {g : Nat → BitVec 64} {d : MachineData} : (entry.envAt k g d).base 1 = g 5 :=
  Env.base_eq (n := 32) rfl

theorem entry_base0 {g : Nat → BitVec 64} {d : MachineData} : (entry.envAt k g d).base 0 = g 17 :=
  Env.base_eq (n := 488) rfl

/-- **The entry's leaf at block `start`'s head**: the block's words. -/
theorem blockG_entry (hx : Ok x) (hc : x.cl.start < x.cl.stop) (hcs : x.cl.stop * 1024 ≤ x.cells) :
    BlockG x x.cl.start (gOf σE50 (entry.envAt k (gE x.m0) x.m0)) := by
  have hst := hx.stop_le hcs
  set env := entry.envAt k (gE x.m0) x.m0 with henv
  have h4 : env.vars 4 = BitVec.ofNat 64 x.cl.start := by
    have e : gE x.m0 4 = reg x.m0 .rsi := gE_reg x.m0 .rsi
    rw [entry_vars, e]
    apply BitVec.eq_of_toNat_eq
    rw [hx.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h5 : env.vars 5 = x.y.data := by
    have e : gE x.m0 5 = reg x.m0 .rdi := gE_reg x.m0 .rdi
    rw [entry_vars, e, hx.rdi]
  have hb1 : env.base 1 = x.y.data := by rw [entry_base1]; exact h5
  have ld : ∀ {o : Nat} {v : BitVec 64}, WordAt x.m0.dmem (x.y.data + BitVec.ofNat 64 o) 8 v.toNat →
      env.load 1 o 8 = v := fun h ↦ by
    rw [load_wordAt (env := env) (by rw [hb1]; exact h), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have shl : ∀ s, shiftCount .W64 (BitVec.ofNat 64 s) = s → x.cl.start * 2 ^ s < 2 ^ 64 →
      BinOp.apply .shl .W64 (env.vars 4) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (x.cl.start * 2 ^ s) :=
    fun s hc hs ↦ by rw [h4]; exact shl_ofNat hs hc
  have s13 := shl 13 (by decide) (by rw [show 2 ^ 13 = 8192 from rfl]; omega)
  have s10 := shl 10 (by decide) (by rw [show 2 ^ 10 = 1024 from rfl]; omega)
  rw [show (2 : Nat) ^ 13 = 8192 from rfl] at s13
  rw [show (2 : Nat) ^ 10 = 1024 from rfl] at s10
  have e8 : x.cl.start * 8192 = 8192 * x.cl.start := Nat.mul_comm _ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, le_rfl, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gOf_keep rfl, entry_vars, gE_18]
  · rw [gOf_keep rfl, entry_vars, gE_19]
  · rw [gOf_some rfl]; exact ld (o := 8) hx.wPl
  · rw [gOf_some rfl]; exact ld (o := 16) hx.wQ
  · rw [gOf_some rfl]; exact ld (o := 24) hx.wCp
  · rw [gOf_some rfl]
    exact ld (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hx.wX)
  · rw [gOf_some rfl]; exact h4
  · rw [gOf_some rfl]
    show BinOp.apply .sub .W64 (env.base 0 + BitVec.ofInt 64 168) (BinOp.apply .shl .W64 (env.vars 4)
      (BitVec.ofNat 64 13)) = _
    rw [s13, entry_base0, gE_17, e8]
    simp only [BinOp.apply, low_W64, ext_W64, Ctx.buf, Ctx.fr, Ctx.rsp0]
    rfl
  · rw [gOf_some rfl]
    show BinOp.apply .or .W64 (BinOp.apply .shl .W64 (env.vars 4) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 7) = _
    rw [s10, or7 (by omega), Nat.mul_comm]
  · rw [gOf_some rfl]
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.vars 4) (BitVec.ofNat 64 13)) (BitVec.ofNat 64 64) = _
    rw [s13, e8]; simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  · rw [gOf_some rfl]
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.vars 4) (BitVec.ofNat 64 13)) (BitVec.ofNat 64 63) = _
    rw [s13, e8]; simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  · rw [gOf_some rfl]
    show BinOp.apply .shl .W64 (env.vars 4) (BitVec.ofNat 64 13) = _
    rw [s13, e8]
  · rw [gOf_some rfl]
    show UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (env.vars 4) (BitVec.ofNat 64 13)) = _
    rw [s13, e8]
    simp only [UnOp.apply, low_W64, ext_W64]

/-- **From the entry to block `start`'s head**, the claim nonempty. -/
theorem entry_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hc : x.cl.start < x.cl.stop)
    (hcs : x.cl.stop * 1024 ≤ x.cells) :
    Eventually tr (fun st ↦ ∃ g, At2 k x.m0 480 x.Out NoH c50 (P50 x x.cl.start) g st)
      ⟨x.m0, Kraken.label! memoryImageTrampoline⟩ := by
  have hA := entry_at hp hx (P := fun _ _ ↦ True) trivial
  refine At2.walkR hW.lift hp hA (hW.entryIn (k := k) hx) wEntry ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc', _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have h1 : (!(CmpOp.apply .ult .W64 ((entry.envAt k (gE x.m0) x.m0).vars 4)
        ((entry.envAt k (gE x.m0) x.m0).vars 3))) = true := hc'.1
    have e4 : gE x.m0 4 = reg x.m0 .rsi := gE_reg x.m0 .rsi
    have e3 : gE x.m0 3 = reg x.m0 .rdx := gE_reg x.m0 .rdx
    rw [entry_vars, entry_vars, e4, e3, CmpOp.apply, low_W64, low_W64] at h1
    have : ¬ (reg x.m0 .rsi).toNat < (reg x.m0 .rdx).toNat := by simpa [BitVec.ult] using h1
    rw [hx.rsi, hx.rdx] at this
    exact this hc
  · have hpc' : st'.pc = Host.addrOf (k + c50.i) := hpc
    have hb := blockG_entry (k := k) hx hc hcs
    have h17 : gOf σE50 (entry.envAt k (gE x.m0) x.m0) 17 = x.fr := by
      rw [gOf_keep rfl, entry_vars, gE_17]; rfl
    have hfr : Fresh2 x.m0 st'.data x.Out c50 (gOf σE50 (entry.envAt k (gE x.m0) x.m0)) 4 :=
      fresh_read hx (hA.kept.trans (hm.kept_ro hA.wf)) (by
          show (c50.regions _)[0]? = _; rw [Cut.regions_get]; simp [c50, base, rsB, h17])
        (fun r h4 hr ↦ ⟨by simp [c50, base] at hr ⊢; omega, by simp [c50, base]⟩)
        (fun r hr hro ↦ by simp [c50, base] at hr hro ⊢; omega)
        (fun r h4 b n hb' ↦ by
          have hr8 : r < 8 := regions_lt (B := c50.toCut) hb'
          rw [Cut.regions_get, show c50.rs = rsB.take 8 from rfl, List.getElem?_take_of_lt hr8] at hb'
          obtain ⟨⟨j, n'⟩, hj, he⟩ := Option.map_eq_some_iff.mp hb'
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hx.read_rsB hb.toBaseG h4 hj (fun h ↦ by omega))
    have hal : ∀ q ∈ c50.aliases, q.1.eval (c50.envAt k (gOf σE50 (entry.envAt k (gE x.m0) x.m0)) st'.data) =
        (c50.envAt k (gOf σE50 (entry.envAt k (gE x.m0) x.m0)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
      aliases4_ok rfl
    have hs := leaf_scratch hx (A := entry) rfl hA hm lim_wEntry1
    have hcols : x.MemAt (fun _ ↦ lineOff x.cl.start 0) st'.data.dmem :=
      (hx.memAt_scratch (memAt_entry x) hs).congr fun _ _ ↦ by simp [lineOff]
    have hP : P50 x x.cl.start (gOf σE50 (entry.envAt k (gE x.m0) x.m0)) st'.data :=
      ⟨hb, hcols, hm.df.trans hx.df⟩
    exact .done _ ⟨_, edge (P' := P50 x x.cl.start) hA hm hpc' eE50 hfr hal (fun q hq ↦ by cases hq) hP⟩

end


/-! ## The block's head -/

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
theorem regions0 {A : Cut2} (h0 : A.rs[0]? = some (17, 488)) {g : Nat → BitVec 64} (h17 : g 17 = x.fr) :
    (A.regions g)[0]? = some (x.fr, 488) := by
  rw [Cut.regions_get, h0]; simp [h17]

/-- **An edge into a line's head** of block `t`, its first line or the next: the line's ghosts given. -/
theorem toLH (hx : Ok x) {A : Cut2} (hA0 : A.rs[0]? = some (17, 488))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 480 x.Out NoH A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + cLH.i)) {σ : List (Nat × Sym)} {p : Nat} (hp : 8 ≤ p)
    (hok : edgeOkF 18 σ A cLH p S (limOf S) = true ∧ (A.dirty ++ limOf S).all (covered σ [] A cLH) = true)
    (h17 : σ.lookup 17 = none)
    (hlim : (limOf S).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true) {t L : Nat}
    (hmem : x.MemAt (fun _ ↦ lineOff t L) st.data.dmem) (hdf : st.data.df = false)
    (hline : LineG x t L (gOf σ (A.envAt k g st.data))) :
    At2 k x.m0 480 x.Out NoH cLH (PLH x t L) (gOf σ (A.envAt k g st.data)) st' := by
  have hmem' := hx.memAt_scratch hmem (leaf_scratch hx hA0 hA hm hlim)
  have g17 : gOf σ (A.envAt k g st.data) 17 = x.fr := by
    rw [gOf_keep h17]; exact hA.fixed.base_eq
  have hfr : Fresh2 x.m0 st'.data x.Out cLH (gOf σ (A.envAt k g st.data)) p := by
    have := hp
    refine fresh_read hx (hA.kept.trans (hm.kept_ro hA.wf)) (regions0 rfl g17)
      (fun r h8 hr ↦ ⟨by simp [cLH, base, rsB, roB] at hr ⊢; omega, by simp [cLH, base]⟩)
      (fun r hr hro ↦ by simp [cLH, base, rsB, roB] at hr hro ⊢; omega)
      (fun r hr b n hb' ↦ ?_)
    have hr9 : r < 9 := regions_lt (B := cLH.toCut) hb'
    rw [Cut.regions_get] at hb'
    obtain ⟨⟨j, n'⟩, hj, he⟩ := Option.map_eq_some_iff.mp hb'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hx.read_rsB hline.toBaseG (by omega) hj fun _ ↦ hline.g25
  have hal := aliasesB_ok (k := k) (B := cLH) rfl (g := gOf σ (A.envAt k g st.data)) (d := st'.data)
    (by rw [hline.g22, hline.g21]; exact (hx.pair_words hmem'.1).1)
    (by rw [hline.g22, hline.g25]; exact (hx.pair_words hmem'.1).2)
  exact edge hA hm hpc hok hfr hal (fun q hq ↦ by cases hq) ⟨hline, hmem', hm.df.trans hdf⟩

/-- The environment's facts at a block's head, in the cut's environment. -/
theorem block_env (hx : Ok x) {A : Cut2} (hrs : A.rs.take 8 = rsB.take 8) {g : Nat → BitVec 64} {d : MachineData}
    (hb : BaseG x g) (hmem : SameOutside x.m0.dmem d.dmem x.Mod) :
    (A.envAt k g d).load 4 0 1 = BitVec.ofNat 64 16 ∧
      (A.envAt k g d).load 7 16 8 = BitVec.ofNat 64 x.mem.pages.size ∧
      (A.envAt k g d).load 7 8 8 = x.y.pb ∧
      (A.envAt k g d).load 5 8 8 = x.y.gp := by
  have hr : ∀ r, r < 8 → A.rs[r]? = (rsB.take 8)[r]? := fun r hr ↦ by
    rw [← hrs, List.getElem?_take_of_lt hr]
  have b4 : (A.envAt k g d).base 4 = x.y.pl := by rw [base_of (n := 1) (hr 4 (by decide)), hb.g21]
  have b5 : (A.envAt k g d).base 5 = x.y.q := by rw [base_of (n := 16) (hr 5 (by decide)), hb.g22]
  have b7 : (A.envAt k g d).base 7 = x.y.x := by rw [base_of (n := 32) (hr 7 (by decide)), hb.g24]
  obtain ⟨-, hlen, ⟨cap, -, hptr, hl, -⟩, -⟩ := hx.cellsAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [load_wordAt (env := A.envAt k g d) (v := 16) (by
      rw [b4]; exact hx.word_in hmem r_pl (o := 0) (by decide) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hx.pl16))]
  · rw [load_wordAt (env := A.envAt k g d) (by
      rw [b7]; exact hx.word_in hmem r_x (o := 16) (by decide) (UsizeAt.wordAt hl))]
  · rw [load_wordAt (env := A.envAt k g d) (by
      rw [b7]; exact hx.word_in hmem r_x (o := 8) (by decide) (UsizeAt.wordAt hptr)),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [load_wordAt (env := A.envAt k g d) (by
      rw [b5]; exact hx.word_in hmem r_q (o := 8) (by decide) hx.qGp), BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- Block `t`'s index of its page: `1024 t >> 16`. -/
theorem idx_eval {t : Nat} (ht : t * 1024 < 2 ^ 64) (v28 pl : BitVec 64) (h28 : v28 = BitVec.ofNat 64 t)
    (hpl : pl = BitVec.ofNat 64 16) :
    BinOp.apply .shr .W64 (BinOp.apply .shl .W64 v28 (BitVec.ofNat 64 10)) (UnOp.apply (.zext .W8) .W32 pl) =
      BitVec.ofNat 64 (t / 64) ∧ BinOp.apply .shl .W64 v28 (BitVec.ofNat 64 10) = BitVec.ofNat 64 (t * 1024) := by
  have hs : BinOp.apply .shl .W64 v28 (BitVec.ofNat 64 10) = BitVec.ofNat 64 (t * 1024) := by
    rw [h28]; exact shl_ofNat (s := 10) ht (by decide)
  refine ⟨?_, hs⟩
  rw [hs, hpl, zext16, shr16 ht]
  congr 1
  omega

end


/-! ## From a block's head to its first line -/

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- The block's index bound: `t · 1024` fits. -/
theorem BlockG.t1024 (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {t : Nat} {g : Nat → BitVec 64}
    (hb : BlockG x t g) : t * 1024 + 1024 ≤ 2305843009213693952 := by
  have h1 : x.cl.stop ≤ 2251799813685248 := by have := hx.stop_le hcs; omega
  calc t * 1024 + 1024 = (t + 1) * 1024 := (Nat.succ_mul t 1024).symm
    _ ≤ x.cl.stop * 1024 := Nat.mul_le_mul_right _ hb.hi
    _ ≤ 2251799813685248 * 1024 := Nat.mul_le_mul_right _ h1

/-- The empty block's test fails: `1024 t ≠ -1024`. -/
theorem shl_ne (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {t : Nat} {g : Nat → BitVec 64} (hb : BlockG x t g)
    {v : BitVec 64} (hv : v = BitVec.ofNat 64 (t * 1024)) :
    CmpOp.apply .eq .W64 v (BitVec.ofNat 64 18446744073709550592) = false := by
  have h1 := hb.t1024 hx hcs
  have h64 : t * 1024 < 18446744073709551616 := by omega
  subst hv
  simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] at this
  simp at this
  omega

/-- **Block `t`'s first line**, at the line's head: its words. -/
theorem lineG_first {t : Nat} {g g' : Nat → BitVec 64} (hb : BlockG x t g) (hb' : BlockG x t g')
    (h25 : g' 25 = x.y.gp) (h29 : g' 29 = x.pageW t) (h36 : g' 36 = g 34) (h37 : g' 37 = g 33)
    (h38 : g' 38 = g 32) (h39 : g' 39 = g 31) (h40 : g' 40 = 0) : LineG x t 0 g' where
  toBlockG := hb'
  hL := by decide
  g25 := h25
  g29 := h29
  g36 := by rw [h36, hb.g34]; simp [lineOff]
  g37 := by rw [h37, hb.g33]; simp [lineOff]
  g38 := by rw [h38, hb.g32]; simp [lineOff]
  g39 := by rw [h39, hb.g31]; simp [cellNo]
  g40 := by rw [h40]; simp


/-- **The edge to the page's slot** (`c61`): the page's index, `1024 t`, the slot. -/
theorem step50_61 (hx : Ok x) {g : Nat → BitVec 64} {st st' : MachineState}
    {t : Nat} (hA : At2 k x.m0 480 x.Out NoH c50 (P50 x t) g st) (hb : BlockG x t g)
    (hmem : x.MemAt (fun _ ↦ lineOff t 0) st.data.dmem) (hdf : st.data.df = false)
    (hm : Match (c50.envAt k g st.data) w50.S2 st'.data) (hpc : st'.pc = Host.addrOf (k + c61.i))
    (hpg : t / 64 < x.mem.pages.size)
    (hidx : BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (g 28) (BitVec.ofNat 64 10))
      (UnOp.apply (.zext .W8) .W32 ((c50.envAt k g st.data).load 4 0 1)) = BitVec.ofNat 64 (t / 64))
    (hshl : BinOp.apply .shl .W64 (g 28) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (t * 1024))
    (e78 : (c50.envAt k g st.data).load 7 8 8 = x.y.pb) :
    At2 k x.m0 480 x.Out NoH c61 (P61 x t) (gOf σ50_61 (c50.envAt k g st.data)) st' := by
  generalize hg' : gOf σ50_61 (c50.envAt k g st.data) = g'
  have hg'' := hg'.symm
  have hmem' := hx.memAt_scratch hmem (leaf_scratch hx rfl hA hm lim_w50_2)
  have hb' : BlockG x t g' := hg' ▸ hb.keep rfl (by decide)
  have g41 : g' 41 = BitVec.ofNat 64 (t / 64) := by rw [hg'', gOf_some rfl]; exact hidx
  have g42 : g' 42 = BitVec.ofNat 64 (t * 1024) := by rw [hg'', gOf_some rfl]; exact hshl
  obtain ⟨-, -, -, -, hpages⟩ := hx.cellsAt
  obtain ⟨-, hslot, -, -⟩ := hpages (t / 64) hpg
  have hpb := hx.readNoWrap r_pb
  have h8 : t / 64 * 8 = 8 * (t / 64) := Nat.mul_comm _ _
  have g26 : g' 26 = x.y.pb + BitVec.ofNat 64 (8 * (t / 64)) := by
    rw [hg'', gOf_some rfl]
    show BinOp.apply .add .W64 ((c50.envAt k g st.data).load 7 8 8)
      (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (g 28) (BitVec.ofNat 64 10))
        (UnOp.apply (.zext .W8) .W32 ((c50.envAt k g st.data).load 4 0 1))) (BitVec.ofNat 64 8)) = _
    rw [e78, hidx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, h8]
  have g17 : g' 17 = x.fr := by rw [hg'', gOf_keep rfl]; exact hA.fixed.base_eq
  have hfr : Fresh2 x.m0 st'.data x.Out c61 g' 8 := by
    refine fresh_read hx (hA.kept.trans (hm.kept_ro hA.wf)) (regions0 rfl g17)
      (fun r h8 hr ↦ ⟨by simp [c61, base, rsB] at hr ⊢; omega, by simp [c61, base]⟩)
      (fun r hr hro ↦ by simp [c61, base, rsB] at hr hro ⊢; omega)
      (fun r hr b n hb' ↦ ?_)
    have hr9 : r < 9 := regions_lt (B := c61.toCut) hb'
    obtain rfl : r = 8 := by omega
    have e : (c61.regions g')[8]? = some (g' 26, 8) := rfl
    rw [e] at hb'
    cases hb'
    rw [g26]
    refine ⟨_, _, 8 * (t / 64), r_pb, rfl, by omega, by decide, UsizeAt.mapped hslot⟩
  have hal : ∀ q ∈ c61.aliases, q.1.eval (c61.envAt k g' st'.data) =
      (c61.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact aliases4_ok (B := c61) rfl q hq
    · rw [List.mem_singleton] at hq
      subst hq
      obtain ⟨-, -, e78', -⟩ := block_env hx (A := c61) (d := st'.data) rfl hb'.toBaseG hmem'.1
      show BinOp.apply .add .W64 ((c61.envAt k g' st'.data).load 7 8 8)
        (BinOp.apply .mul .W64 (g' 41) (BitVec.ofNat 64 8)) = (c61.envAt k g' st'.data).base 8 + BitVec.ofInt 64 0
      rw [e78', g41, base_of (n := 8) (show c61.rs[8]? = some (26, 8) from rfl), g26,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, h8]
  have hP : P61 x t g' st'.data := ⟨hb', hpg, g41, g42, g26, hmem', hm.df.trans hdf⟩
  subst hg'
  exact edge (B := c61) (P' := P61 x t) (S := w50.S2) (σ := σ50_61) (p := 8) hA hm hpc e50_61' hfr hal
    (fun q hq ↦ by cases hq) hP

/-- **From the page's slot to the first line**. -/
theorem step61 (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hcs : x.cl.stop * 1024 ≤ x.cells)
    {g : Nat → BitVec 64}
    {st : MachineState} {t : Nat} (hA : At2 k x.m0 480 x.Out NoH c61 (P61 x t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH cLH (PLH x t 0) g' st') st := by
  obtain ⟨hb, hpg, g41, g42, g26, hmem, hdf⟩ := hA.p
  have hne := shl_ne hx hcs hb g42
  have hin : c61.In Rd Wr g := by
    refine hW.rsIn hx hA hb.toBaseG (p := 8) (fun r hr ↦ by revert r; decide) (fun r hr ↦ by revert r; decide) (fun h ↦
        absurd h (by decide)) fun r hr b n h ↦ ?_
    have hr9 : r < 9 := regions_lt (B := c61.toCut) h
    obtain rfl : r = 8 := by omega
    have e : (c61.regions g)[8]? = some (g 26, 8) := rfl
    rw [e] at h
    cases h
    refine .inl ⟨by decide, ?_⟩
    rw [g26]
    exact hW.sub hx r_pb (by omega)
  refine At2.walkR hW.lift hp hA hin w61 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (g 42) (BitVec.ofNat 64 18446744073709550592) = true := hc.1
    exact Bool.false_ne_true (hne.symm.trans h1)
  · obtain ⟨-, -, -, -, hpages⟩ := hx.cellsAt
    obtain ⟨-, hslot, -, -⟩ := hpages (t / 64) hpg
    have hpage : (c61.envAt k g st.data).load 8 0 8 = x.y.pages (t / 64) := by
      rw [load_wordAt (env := c61.envAt k g st.data) (by
          rw [base_of (n := 8) (show c61.rs[8]? = some (26, 8) from rfl), g26]
          have := hx.word_in hmem.1 r_pb (o := 8 * (t / 64)) (by omega) (UsizeAt.wordAt hslot)
          rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hb' := hb.keep (σ := σ61LH) (env := c61.envAt k g st.data) rfl (by decide)
    refine .done _ ⟨_, toLH hx rfl hA hm hpc le_rfl e61LH rfl lim_w61_1
      (hmem.congr fun _ _ ↦ by simp [lineOff]) hdf (lineG_first hb hb' ?_ ?_ ?_ ?_ ?_ ?_ ?_)⟩
    · rw [gOf_some rfl]
      exact (block_env hx (A := c61) (d := st.data) rfl hb.toBaseG hmem.1).2.2.2
    · rw [gOf_some rfl]; simp only [Ctx.pageW, hpg, ite_true]; exact hpage
    all_goals (rw [gOf_some rfl]; rfl)

/-- **From block `t`'s head to its first line's head**, through its page's slot when it has a page. -/
theorem head_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hcs : x.cl.stop * 1024 ≤ x.cells)
    {g : Nat → BitVec 64}
    {st : MachineState} {t : Nat} (hA : At2 k x.m0 480 x.Out NoH c50 (P50 x t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH cLH (PLH x t 0) g' st') st := by
  obtain ⟨hb, hmem, hdf⟩ := hA.p
  have ht := hb.t1024 hx hcs
  have ht64 : t * 1024 < 18446744073709551616 := by omega
  obtain ⟨e4, e7, e78, e58⟩ := block_env hx (A := c50) (d := st.data) rfl hb.toBaseG hmem.1
  obtain ⟨hidx, hshl⟩ := idx_eval (t := t) ht64 _ _ hb.g28 e4
  have hne := shl_ne hx hcs hb hshl
  have hn64 : x.mem.pages.size < 18446744073709551616 := by
    obtain ⟨-, -, ⟨-, -, -, hl, -⟩, -⟩ := hx.cellsAt
    exact hl.1
  have ht64' : t / 64 < 18446744073709551616 := by omega
  have hult : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (t / 64)) (BitVec.ofNat 64 x.mem.pages.size) =
      decide (t / 64 < x.mem.pages.size) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show t / 64 < 2 ^ Width.W64.bits by simp only [Width.bits]; omega),
      Nat.mod_eq_of_lt (show x.mem.pages.size < 2 ^ Width.W64.bits by simp only [Width.bits]; omega)]
  refine At2.walkR hW.lift hp hA (hW.rsIn hx hA hb.toBaseG (p := 8) (fun r hr ↦ by revert r; decide) (fun r hr ↦ by
      revert r; decide) (fun h ↦ absurd h (by decide)) fun r hr b n h ↦ absurd (regions_lt (B := c50.toCut) h)
          (Nat.not_lt.mpr hr)) w50 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `1024 t = -1024`: never.
    exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (g 28) (BitVec.ofNat 64 10))
        (BitVec.ofNat 64 18446744073709550592) = true := hc.1
    exact Bool.false_ne_true (hne.symm.trans h1)
  · -- No page: the first line, its page `0`.
    have h2 : (!(CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (g 28) (BitVec.ofNat 64 10))
        (UnOp.apply (.zext .W8) .W32 ((c50.envAt k g st.data).load 4 0 1)))
        ((c50.envAt k g st.data).load 7 16 8))) = true := hc.2.1
    rw [hidx, e7, hult] at h2
    have hnp : ¬ t / 64 < x.mem.pages.size := by simpa using h2
    have hb' := hb.keep (σ := σ50LH) (env := c50.envAt k g st.data) rfl (by decide)
    refine .done _ ⟨_, toLH hx rfl hA hm hpc le_rfl e50LH rfl lim_w50_1
      (hmem.congr fun _ _ ↦ by simp [lineOff]) hdf (lineG_first hb hb' ?_ ?_ ?_ ?_ ?_ ?_ ?_)⟩
    · rw [gOf_some rfl]; exact e58
    · rw [gOf_some rfl]; simp [Ctx.pageW, hnp]; rfl
    all_goals (rw [gOf_some rfl]; rfl)
  · -- The page's slot, then the first line.
    have h2 : (!(CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (g 28) (BitVec.ofNat 64 10))
        (UnOp.apply (.zext .W8) .W32 ((c50.envAt k g st.data).load 4 0 1)))
        ((c50.envAt k g st.data).load 7 16 8))) = false := hc.1
    rw [hidx, e7, hult] at h2
    have hpg : t / 64 < x.mem.pages.size := by simpa using h2
    have hA61 := step50_61 hx hA hb hmem hdf hm hpc hpg hidx hshl e78
    exact step61 hp hx hW hcs hA61

end


/-! ## A block's end and the epilogue -/

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
/-- A subtraction in two steps, stated without numerals so the kernel checks it generically. -/
theorem sub_step (a b c : BitVec 64) : a - b + -c = a - (b + c) := by ring

omit [Host] in
theorem neg_step (b c : BitVec 64) : -b + -c = -(b + c) := by ring

/-- **The next block's words**. -/
theorem blockG_next {t : Nat} {g g' : Nat → BitVec 64} (hb : BlockG x t g) (hb0 : BaseG x g')
    (ht : t + 1 < x.cl.stop) (h28 : g' 28 = g 28 + BitVec.ofNat 64 1)
    (h30 : g' 30 = g 30 + -BitVec.ofNat 64 8192) (h31 : g' 31 = g 31 + BitVec.ofNat 64 1024)
    (h32 : g' 32 = g 32 + BitVec.ofNat 64 8192) (h33 : g' 33 = g 33 + BitVec.ofNat 64 8192)
    (h34 : g' 34 = g 34 + BitVec.ofNat 64 8192) (h35 : g' 35 = g 35 + -BitVec.ofNat 64 8192) :
    BlockG x (t + 1) g' where
  toBaseG := hb0
  lo := Nat.le_succ_of_le hb.lo
  hi := ht
  g28 := by rw [h28, hb.g28, ← BitVec.ofNat_add]
  g30 := by
    rw [h30, hb.g30, show 8192 * (t + 1) = 8192 * t + 8192 by omega, BitVec.ofNat_add]; exact sub_step _ _ _
  g31 := by rw [h31, hb.g31, ← BitVec.ofNat_add, show 1024 * t + 7 + 1024 = 1024 * (t + 1) + 7 by omega]
  g32 := by rw [h32, hb.g32, ← BitVec.ofNat_add, show 8192 * t + 64 + 8192 = 8192 * (t + 1) + 64 by omega]
  g33 := by rw [h33, hb.g33, ← BitVec.ofNat_add, show 8192 * t + 63 + 8192 = 8192 * (t + 1) + 63 by omega]
  g34 := by rw [h34, hb.g34, ← BitVec.ofNat_add, show 8192 * t + 8192 = 8192 * (t + 1) by omega]
  g35 := by
    rw [h35, hb.g35, show 8192 * (t + 1) = 8192 * t + 8192 by omega, BitVec.ofNat_add]; exact neg_step _ _

/-- **From block `t`'s end**: block `t + 1`'s head, or the epilogue after the claim's last block. -/
theorem end_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hcs : x.cl.stop * 1024 ≤ x.cells)
    {g : Nat → BitVec 64}
    {st : MachineState} {t : Nat} (hA : At2 k x.m0 480 x.Out NoH c38 (P38 x t) g st) :
    Eventually tr (fun st' ↦ (∃ g', At2 k x.m0 480 x.Out NoH c50 (P50 x (t + 1)) g' st') ∨
      ∃ g', At2 k x.m0 480 x.Out NoH c519 (P519 x) g' st') st := by
  obtain ⟨hb, hg25, hmem, hdf⟩ := hA.p
  have hst : x.cl.stop ≤ 2251799813685248 := by have := hx.stop_le hcs; omega
  have hhi := hb.hi
  have g3 : (g 3).toNat = x.cl.stop := by
    show (g Reg64.rdx.idx).toNat = _
    rw [hA.fixed.regs .rdx]; exact hx.rdx
  have heq : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 28) (BitVec.ofNat 64 1)) (g 3) =
      decide (t + 1 = x.cl.stop) := by
    simp only [CmpOp.apply, low_W64, BinOp.apply, ext_W64, hb.g28, ← BitVec.ofNat_add]
    by_cases h : t + 1 = x.cl.stop
    · simp only [h, decide_true, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [g3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      rw [g3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact h this
  have hs := fun {S : SState} {d : MachineData} (hm : Match (c38.envAt k g st.data) S d)
    (hl : (limOf S).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true) ↦ leaf_scratch hx rfl hA hm hl
  refine At2.walkR hW.lift hp hA (hW.rsIn9 hx hA hb.toBaseG hg25 rfl rfl) w38 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The last block: the epilogue.
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 28) (BitVec.ofNat 64 1)) (g 3) = true := hc.1
    rw [heq] at h1
    have hlast : t + 1 = x.cl.stop := by simpa using h1
    have hmem' := hx.memAt_scratch hmem (hs hm lim_w38_0)
    refine .done _ (.inr ⟨_, edge (B := c519) (P' := P519 x) hA hm hpc e38519 (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) ⟨hb.toBaseG.keep rfl (by decide), ?_, hm.df.trans hdf⟩⟩)
    rw [← hlast]; exact hmem'
  · -- The next block.
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 28) (BitVec.ofNat 64 1)) (g 3) = false := hc.1
    rw [heq] at h1
    have hnext : t + 1 < x.cl.stop := by simp at h1; omega
    have hmem' := hx.memAt_scratch hmem (hs hm lim_w38_0)
    have hb' : BaseG x (gOf σ3850 (c38.envAt k g st.data)) := hb.toBaseG.keep rfl (by decide)
    have hP : P50 x (t + 1) (gOf σ3850 (c38.envAt k g st.data)) st'.data := by
      have l1 : ∀ (j n : Nat) (h : σ3850.lookup j = some (.bin .add .W64 (.lit n) (.var j))),
          gOf σ3850 (c38.envAt k g st.data) j = g j + BitVec.ofNat 64 n := fun j n h ↦ by
        rw [gOf_some h]; exact (add_lit (g j) n).1
      refine ⟨blockG_next hb hb' hnext ?_ ?_ (l1 31 1024 rfl) (l1 32 8192 rfl) (l1 33 8192 rfl)
        (l1 34 8192 rfl) ?_, hmem'.congr fun _ _ ↦ rfl, hm.df.trans hdf⟩
      · rw [gOf_some rfl]; exact (add_lit (g 28) 1).2
      · rw [l1 30 18446744073709543424 rfl, lit_m8192]
      · rw [l1 35 18446744073709543424 rfl, lit_m8192]
    exact .done _ (.inl ⟨_, edge (B := c50) (P' := P50 x (t + 1)) hA hm hpc e3850 (fresh2_none (by decide))
      (aliases4_ok rfl) (fun q hq ↦ by cases hq) hP⟩)

/-- **The epilogue returns**: the claim's blocks written, memory changed only on the claim's stack and
in the columns, the callee-saved registers kept. -/
theorem exit_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 480 x.Out NoH c519 (P519 x) g st) :
    Eventually tr (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      Saved x.m0 st'.data ∧ x.MemAt (fun _ ↦ lineOff x.cl.stop 0) st'.data.dmem ∧ st'.data.df = false) st := by
  obtain ⟨hb, hmem, hdf⟩ := hA.p
  obtain ⟨hex, hl⟩ := w519_exit
  refine At2.walkR hW.lift hp hA (hW.rsIn hx hA hb (p := 4) (fun r hr ↦ by revert r; decide) (fun r hr ↦ by
      revert r; decide) (fun h ↦ absurd h (by decide)) fun r hr b n h ↦ absurd (regions_lt (B := c519.toCut) h)
          (Nat.not_lt.mpr hr)) w519 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hpc', hsp', hsv, -⟩ := At2.exit hA hm hpc hex
  have hs := leaf_scratch hx (A := c519) rfl hA hm hl
  exact .done _ ⟨hpc', hsp', hsv, hx.memAt_scratch hmem hs, hm.df.trans hdf⟩

end

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
