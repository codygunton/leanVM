module

public import ProverAsm.Bus.X64.Products.BL.Step
public import ProverAsm.Bus.X64.Products.BL.Walks.Leaves0
public import ProverAsm.Bus.X64.Products.BL.Walks.Leaves1
public import ProverAsm.Bus.X64.Products.BL.Walks.Leaves2

/-!
# `gkr::prove_products_with`: `BL`'s levels' loop

- `ok641`: the walk from `c641`'s call of `malloc` for `next` (`σ641`, RDI `24 capL`), per tree;
- `hdr_base`: `c641`'s own region, `layers[level]`'s header (`hdrL`); `neL_toNat`, `capL_toNat`:
  the tail's flag and `next`'s capacity off its length;
- `c641_c670`: `next`'s `malloc`, from the levels' loop (`XL`) to `c670` (`X670`: the current
  level as its header holds it, `next`'s block null or `NextBlk`).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverAsm.Bus.X64.Coarsen (load_usize)

set_option Elab.async false

@[expose] public section

theorem ok641 : ∀ t < 3, ((run code jumpTargets stops (c641 t).i (c641 t).S).getD []).all (fun l =>
    l.stop != .call "malloc" 670 ||
      (callOk2 σ641 [(.rax, 60)] [] (c641 t) (c670 t) 25 l.S [(9, 0, 8), (8, 40, 1448)] [] [] &&
        l.S.reg .rsp == some (.ptr 8 (-8)) && l.S.reg .rdi == some (x3 (.bin .mul .W64 capL (.lit 8))))) = true
  | 0, _ => ok641_0
  | 1, _ => ok641_1
  | 2, _ => ok641_2
  | _ + 3, h => absurd h (by omega)

theorem ok670 : ∀ t < 3, ((run code jumpTargets stops (c670 t).i (c670 t).S).getD []).all (fun l =>
    l.stop != .at 678 || (edgeOk2 [] (c670 t) (c678 t) 25 l.S [(8, 160, 168)] &&
      decide (l.conds.head? = some (nz60, true)))) = true
  | 0, _ => ok670_0
  | 1, _ => ok670_1
  | 2, _ => ok670_2
  | _ + 3, h => absurd h (by omega)

section
variable [Kraken.Labels]

/-- **`nz60`**: `next`'s block not null. -/
theorem nz60_ne {env : Env} (h : nz60.eval env = true) : env.vars 60 ≠ 0 := by
  intro h0
  simp only [nz60, SBool.eval, Sym.eval, h0] at h
  exact absurd h (by decide)

/-- **`layers[level]`'s header** (`aL`), the level below `64`. -/
theorem aL_eval (env : Env) (h58 : (env.vars 58).toNat < 64) :
    aL.1.eval env = off (env.vars 44) (24 * (env.vars 58).toNat) := by
  simp only [aL, x3, Sym.eval, BinOp.apply, low_W64, ext_W64, off]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  rw [Nat.mod_eq_of_lt (a := 2) (by decide), Nat.mod_eq_of_lt (a := 8) (by decide),
    Nat.mod_eq_of_lt (a := (env.vars 58).toNat * 2) (by omega),
    Nat.mod_eq_of_lt (a := (env.vars 58).toNat + (env.vars 58).toNat * 2) (by omega),
    Nat.mod_eq_of_lt (a := ((env.vars 58).toNat + (env.vars 58).toNat * 2) * 8) (by omega),
    Nat.mod_eq_of_lt (a := 24 * (env.vars 58).toNat) (by omega)]
  omega

/-- **The tail's flag** off a level's length `x`: `1` when `x` is no multiple of four. -/
theorem neL_toNat {env : Env} {x : BitVec 64} (h : env.load o0 16 8 = x) :
    (neL.eval env).toNat = if x.toNat % 4 = 0 then 0 else 1 := by
  have e : (x &&& 3#64 = 0#64) ↔ x.toNat % 4 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  have hc : Sym.eval env (Sym.bin .and .W64 (Sym.load o0 16 8) (Sym.lit 3)) = x &&& 3#64 := by rw [← h]; rfl
  have h0 : Sym.eval env (Sym.lit 0) = 0#64 := rfl
  simp only [neL, Sym.eval]
  rcases Decidable.em (x.toNat % 4 = 0) with hx | hx <;> simp [hx, BinOp.apply, SBool.eval, CmpOp.apply] <;>
    simp only [hc, h0, e, hx, ite_true, ite_false] <;> decide

/-- **`next`'s capacity** off a level's length `x` below `2^60`. -/
theorem capL_toNat {env : Env} {x : BitVec 64} (h : env.load o0 16 8 = x) (hx : x.toNat < 2 ^ 60) :
    (capL.eval env).toNat = (x.toNat / 4 + (if x.toNat % 4 = 0 then 0 else 1) + 3) / 4 * 4 := by
  have hne := neL_toNat h
  have := capOf_toNat env (.load o0 16 8) neL (by show (env.load o0 16 8).toNat < _; rw [h]; exact hx)
    (by rw [hne]; split <;> omega)
  rw [show (Sym.load o0 16 8).eval env = x from h, hne] at this
  exact this

/-- `x3 (c * 8)`, RDI of `next`'s `malloc`: `24 c` bytes, for `c` below `2^59`. -/
theorem x3_mul8_toNat (env : Env) (c : Sym) (h : (c.eval env).toNat < 2 ^ 59) :
    ((x3 (.bin .mul .W64 c (.lit 8))).eval env).toNat = 24 * (c.eval env).toNat := by
  simp only [x3, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  rw [Nat.mod_eq_of_lt (a := 2) (by decide), Nat.mod_eq_of_lt (a := 8) (by decide),
    Nat.mod_eq_of_lt (a := (c.eval env).toNat * 8) (by omega),
    Nat.mod_eq_of_lt (a := (c.eval env).toNat * 8 * 2) (by omega),
    Nat.mod_eq_of_lt (a := (c.eval env).toNat * 8 + (c.eval env).toNat * 8 * 2) (by omega)]
  omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- **`layers[level]`'s header** in `layers`' block (`XL`): byte `i` is the block's `24 level + i`. -/
theorem XL.hdr {lines : Nat → BitVec 64 × Nat} {t : Fin 3} {σ : RtState} {g : Nat → BitVec 64} {d : MachineData}
    (h : XL σ0 m0 T lines a t σ g d) {i : Nat} (hi : i < 24) :
    24 * (g 58).toNat + i < 24 * (a.D + 1) ∧
      hdrL g + BitVec.ofNat 64 i = g 44 + BitVec.ofNat 64 (24 * (g 58).toNat + i) := by
  have := h.next
  have := h.le
  exact ⟨by omega, by rw [hdrL, off, addr_add]⟩

/-- **`c670 → c678`**: `next`'s block not null (`nz60`), stored in its slot; `XN`. -/
theorem c670_c678 (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c670 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell sc a t.val (X670 σ0 m0 T sc.lines a t) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c670 t.val).i (c670 t.val).S).getD [])
    (hstop : l.stop = .at 678) {st' : MachineState} (hm : Match ((c670 t.val).envAt k g st.data) l.S st'.data)
    (hc : CondsOk ((c670 t.val).envAt k g st.data) l.conds) (hpc : st'.pc = Host.addrOf (k + (c678 t.val).i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c678 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell sc a t.val (XN σ0 m0 T sc.lines a t) g d)
      (gOf [] ((c670 t.val).envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hAs : Std (c670 t.val) := cB_std
  have hBs : Std (c678 t.val) := cB_std
  let env := (c670 t.val).envAt k g st.data
  have hok' := List.all_eq_true.mp (ok670 t.val t.isLt) l hl
  rw [hstop] at hok'
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨hok, hcond⟩ := hok'
  have hnz : g 60 ≠ 0 := nz60_ne (condsOk_head hcond hc)
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env [(8, 160, 168)] x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hA.fixed hb (by decide) h
  have hN : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬InLim env [(8, 160, 168)] y :=
    fun y hy h => rtMem_not_stack hpre hy (hR y h)
  have hF : ∀ y, InRegions (freedB a) y → ¬InLim env [(8, 160, 168)] y :=
    fun y hy h => regions_not_stack hpre (freed_regions hy) (hR y h)
  have hb' : Base m0 (gOf [] env) st'.data := Base.next (fun _ _ => rfl) hb (hm.df.trans hb.df)
  refine pstep hpre hS hAs hBs hA hm hpc hok (by decide) (fun q hq => ?_)
    (fresh2_none (Nat.le_of_eq (rfl : (c678 t.val).rs.length = 25)))
    (fun q hq => ?_) (fun q hq => ?_)
    (PB.stack hpre hpb hb' (fun _ _ => rfl) hso hk hR fun σ hBx ⟨hxl, hcw, hnb⟩ => ?_)
  · simp only [show (c670 t.val).dirty.tail = [(24, 0, 1)] from rfl, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inr fun x h => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _)
        (show (24, 0, 1) ∈ [(0, 0, 48), (24, 0, 1)] by simp) rfl h)
    · exact .inl rfl
  · simp [c678, cB, cut3, cut2] at hq
  · exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [c678, cB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)
  have hnew := hxl.built.2.1
  have hword : ∀ {o v : Nat}, o + 8 ≤ 24 → UsizeAt st.data.dmem (off (hdrL g) o) v →
      UsizeAt st'.data.dmem (off (hdrL g) o) v := fun {o v} ho h =>
    R.UsizeAt.keep h hso fun i hi => by
      rw [off, addr_add, (hxl.hdr (i := o + i) (by omega)).2]
      exact ((hnew.2.2 _ (hxl.hdr (i := o + i) (by omega)).1).1).elim (hN _) fun h => hF _ (taken_freed h)
  rcases hnb with h0 | hnb
  · exact absurd h0 hnz
  refine ⟨⟨hxl.built.keep hso hk hN hF, hxl.even, hxl.next, hxl.le,
      XSep.frameT hpre hBx hxl.built hxl.sep (fun _ _ => rfl) hso fun x h => .inl (hR x h)⟩,
    ⟨hword (by decide) hcw.1, hword (by decide) hcw.2.1, hcw.2.2⟩, hnb.1, hnb.2.1.kept hk, hnb.2.2.1,
    hnb.2.2.2.1, fun b hb => hnb.2.2.2.2 b (OldBlk.frameT hpre hBx hxl.built hso (fun x h => .inl (hR x h)) hb)⟩

/-- **`c641 → c670`**, `next`'s `malloc(24 cap)` (`cap` the code's capacity off `layers[level]`'s
length): at `c670` with the current level (`CurW`, ghosts 61, 62, 84 off its header) and `next`'s
block (ghost 60) null or a live block handed out during the call (`NextBlk`). -/
theorem c641_c670 (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hmal : MallocSpec rt Sr) (t : Fin 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c641 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell sc a t.val (XL σ0 m0 T sc.lines a t) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c641 t.val).i (c641 t.val).S).getD [])
    (hcall : l.stop = .call "malloc" 670) {st1 : MachineState}
    (hm : Match ((c641 t.val).envAt k g st.data) l.S st1.data)
    (hpc : Stop.Ok ((c641 t.val).envAt k g st.data) k st1 (.call "malloc" (c670 t.val).i)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c670 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell sc a t.val (X670 σ0 m0 T sc.lines a t) g d)
      (gC σ641 [(.rax, 60)] [] ((c641 t.val).envAt k g st.data) st2.data) st2) st1 := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hfx := hA.fixed
  have hAs : Std (c641 t.val) := cB_std
  have hBs : Std (c670 t.val) := cB_std
  let env := (c641 t.val).envAt k g st.data
  have hok' := List.all_eq_true.mp (ok641 t.val t.isLt) l hl
  rw [hcall] at hok'
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok'
  obtain ⟨⟨hok, hrsp⟩, hrdi⟩ := hok'
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf (E.writes_of_call hok)
  have hR1 : ∀ x, InLim env [(9, 0, 8), (8, 40, 1448)] x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  have hN1 : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬InLim env [(9, 0, 8), (8, 40, 1448)] y :=
    fun y hy h => rtMem_not_stack hpre hy (hR1 y h)
  have hF1 : ∀ y, InRegions (freedB a) y → ¬InLim env [(9, 0, 8), (8, 40, 1448)] y :=
    fun y hy h => regions_not_stack hpre (freed_regions hy) (hR1 y h)
  /- the runtime and the loop at the call -/
  obtain ⟨σ, hB0, hxl0⟩ := hpb.rt
  have hB := RtB.stack hpre hB0 (fun _ _ => rfl) hso1 hk1 hR1
  have hla := hB.rt.2.1.1
  have hlvD : (g 58).toNat ≤ a.D := by have := hxl0.next; have := hxl0.le; omega
  have h58 : (g 58).toNat < 64 := by have := hpb.D64; omega
  obtain ⟨hlv44, hnew44, hj⟩ := hxl0.built
  have hnew1 := hnew44.kept hk1
  have hxl1 : Built σ0 m0 T sc.lines a σ st1.data (a.P t) a.D (g 58).toNat (g 44) :=
    Built.keep hxl0.built hso1 hk1 hN1 hF1
  /- `layers[level]`'s header: `c641`'s own region, in `layers`' block -/
  have e59 : env.regions[o0]? = some (g 59, 24) := R.regions_some rfl
  have hb59 : g 59 = hdrL g := by
    have := hA.m.aliases aL.1 o0 0 rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Env.base_eq e59, aL_eval env h58] at this
    exact this.symm
  have hhdr : ∀ i < 24, 24 * (g 58).toNat + i < 24 * (a.D + 1) ∧
      hdrL g + BitVec.ofNat 64 i = g 44 + BitVec.ofNat 64 (24 * (g 58).toNat + i) := fun i hi =>
    ⟨by omega, by rw [hdrL, off, addr_add]⟩
  have hfoot : ∀ i < 24, ¬RtFoot σ Sr st1.data (hdrL g + BitVec.ofNat 64 i) ∧
      ¬scratchRet m0 S (hdrL g + BitVec.ofNat 64 i) := fun i hi => by
    rw [(hhdr i hi).2]
    exact ⟨R.blk_not_foot hpre hSr hb.loc hr hla hlv44 (hnew1.mono fun _ => taken_freed) (hhdr i hi).1,
      rtMemT_not_stack hpre ((hnew44.2.2 _ (hhdr i hi).1).1.imp_right taken_freed)⟩
  /- the header's pointer and length, loaded by the edge -/
  obtain ⟨lc, ⟨cap, q, -, h8, h16, hle, -, hblk⟩, hsl⟩ := hj _ hlvD
  have hlc0 : 0 < lc.length := by
    split at hsl
    · exact hsl.1
    · rename_i hn
      exact absurd ⟨le_rfl, hxl0.even⟩ hn
  have hq : env.load o0 8 8 = q := by
    rw [load_usize e59 (by rw [hb59]; exact h8), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hn : env.load o0 16 8 = BitVec.ofNat 64 lc.length := load_usize e59 (by rw [hb59]; exact h16)
  have hlen : lc.length < 2 ^ 60 := by
    rcases hblk with hc | ⟨-, hn' | ht⟩
    · omega
    · have := hn'.2.1; unfold NoWrap at this; omega
    · have := (region_ok hpre (show (q, 24 * cap) ∈ a.regions m0 by
        simp only [ProductsArgs.regions, List.mem_append]; exact .inr ht)).1
      unfold NoWrap at this; omega
  have hlenN : (BitVec.ofNat 64 lc.length).toNat = lc.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  /- the block's size -/
  obtain ⟨capN, hcapN⟩ : ∃ c, c = (lc.length / 4 + (if lc.length % 4 = 0 then 0 else 1) + 3) / 4 * 4 := ⟨_, rfl⟩
  have hi1 : (if lc.length % 4 = 0 then 0 else 1) ≤ 1 := by split <;> omega
  have hcapL : (capL.eval env).toNat = capN := by
    rw [capL_toNat hn (by rw [hlenN]; exact hlen), hlenN, hcapN]
  have hrdi' : (reg st1.data .rdi).toNat = 24 * capN := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, x3_mul8_toNat env capL (by rw [hcapL]; omega), hcapL]
  /- the ghosts after the call -/
  have hgC : ∀ d2 : MachineData, ∀ j, j ≠ 60 → j ≠ 61 → j ≠ 62 → j ≠ 84 →
      gC σ641 [(.rax, 60)] [] env d2 j = g j := fun d2 j h60 h61 h62 h84 => by
    have e : gC σ641 [(.rax, 60)] [] env d2 j = gOf σ641 env j := by
      simp [gC, gOf, show (60 == j) = false from by simpa using Ne.symm h60]
    rw [e, gOf_out (fun q hq => by
      simp only [σ641, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (dsimp only; omega)) env]
    rfl
  have hap := rt_apart hpre hS hSr hAs (fun r hr => by
      simp only [c641, cB, cut3, cut2, o0, own, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega) (R.cut3_task g) hA hpb.task hk1 hr hB.rt (fun r hr b n hbr i hi => by
      have hr26 : r < 26 := (show (c641 t.val).rs.length = 26 from rfl) ▸ R.regions_lt hbr
      obtain rfl : r = 25 := by omega
      rw [show (25 : Nat) = o0 from rfl, e59] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      rw [hb59]
      exact hfoot i hi)
  have hcap0 : 0 < capN := by
    rw [hcapN]
    split <;> omega
  refine pcall hpre hS hAs hBs hA hm hpc (hmal σ)
    ⟨callee_rtPreM hpre hSr hb.loc hr hk0 hB.rt, by rw [hrdi']; omega, hm.df.trans hb.df⟩
    (σ := σ641) (res := [(.rax, 60)]) (resM := []) (p := 25) (lim := [(9, 0, 8), (8, 40, 1448)]) (clim := [])
    hok (by decide) (by decide) (fun q hq => ?_) (Rc := fun x => RtFoot σ Sr st1.data x ∨ False) fun st2 ⟨⟨σ', hal⟩, hdf2⟩ => ?_
  · simp only [show (c641 t.val).dirty.tail = [(24, 0, 1)] from rfl, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inr fun x h st2 => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _)
        (show (24, 0, 1) ∈ [(0, 0, 48), (24, 0, 1)] by simp)
        (hgC st2.data taskG (by decide) (by decide) (by decide) (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
  have hpost := hal.1
  obtain ⟨hce, hrt2⟩ := rt_callEffE hpre hSr hA hm hr (List.Subset.refl _) hB.rt hpost (E := fun _ => False)
    (fun _ h => h.elim) (clim := []) (fun _ h => h.elim) (fun _ h => h.elim) (.allocated hB.rt hk0 hal.2.1)
    (fun r b n hbr i hi h => h.elim (hap r b n hbr i hi) id) (B := c670 t.val) (p := 25)
    (g' := gC σ641 [(.rax, 60)] [] env st2.data)
  have hkl : KeepsLive σ σ' := by
    intro b hb'
    rcases hal.2 with ⟨-, hl'⟩ | ⟨-, -, -, hl'⟩ <;> rw [hl'] <;> simp [hb']
  have hg' := hgC st2.data
  have hso2 := hpost.2.2.2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hR2 : ∀ i < 24, ¬(σ.own (hdrL g + BitVec.ofNat 64 i) ∨ scratch st1.data Sr (hdrL g + BitVec.ofNat 64 i) ∨
      False ∨ (st1.data.dmem.get? (hdrL g + BitVec.ofNat 64 i)).isNone) := fun i hi h => by
    rcases h with h | h | h | h
    · exact (hfoot i hi).1 (.inl h)
    · exact (hfoot i hi).1 (.inr (.inl h))
    · exact h
    · exact (hfoot i hi).1 (.inr (.inr h))
  have hR1h : ∀ i < 24, ¬InLim env [(9, 0, 8), (8, 40, 1448)] (hdrL g + BitVec.ofNat 64 i) :=
    fun i hi h => (hfoot i hi).2 (hR1 _ h)
  /- a word of the header, from `st` to `st2` -/
  have hword : ∀ {o v : Nat}, o + 8 ≤ 24 → UsizeAt st.data.dmem (off (hdrL g) o) v →
      UsizeAt st2.data.dmem (off (hdrL g) o) v := fun ho h =>
    R.UsizeAt.keep (R.UsizeAt.keep h hso1 fun i hi => by rw [off, addr_add]; exact hR1h _ (by omega)) hso2
      fun i hi => by rw [off, addr_add]; exact hR2 _ (by omega)
  have e44 := hg' 44 (by decide) (by decide) (by decide) (by decide)
  have e58 := hg' 58 (by decide) (by decide) (by decide) (by decide)
  have e72 := hg' 72 (by decide) (by decide) (by decide) (by decide)
  have ehdr : hdrL (gC σ641 [(.rax, 60)] [] env st2.data) = hdrL g := by rw [hdrL, hdrL, e44, e58]
  have e61 : gC σ641 [(.rax, 60)] [] env st2.data 61 = q := hq
  have e62 : gC σ641 [(.rax, 60)] [] env st2.data 62 = BitVec.ofNat 64 lc.length := hn
  have e84 : (gC σ641 [(.rax, 60)] [] env st2.data 84).toNat = if lc.length % 4 = 0 then 0 else 1 := by
    rw [show gC σ641 [(.rax, 60)] [] env st2.data 84 = neL.eval env from rfl, neL_toNat hn, hlenN]
  have e60 : gC σ641 [(.rax, 60)] [] env st2.data 60 = reg st2.data .rax := by simp [gC]
  have hgo : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120) ∨ j = 44) →
      gC σ641 [(.rax, 60)] [] env st2.data j = g j := fun j hj => by
    have : j ≠ 60 ∧ j ≠ 61 ∧ j ≠ 62 ∧ j ≠ 84 := by
      rcases hj with ⟨t', rfl⟩ | hj | rfl <;> first | omega | (fin_cases t' <;> decide)
    exact hg' j this.1 this.2.1 this.2.2.1 this.2.2.2
  /- the headers `BL` reads: off the call's footprint -/
  have hfr : ∀ x, ¬RtFoot σ Sr st1.data x →
      ¬(fun p => σ.own p ∨ scratch st1.data Sr p ∨ False ∨ (st1.data.dmem.get? p).isNone) x := fun x h hr => h (by
    rcases hr with hr | hr | hr | hr
    exacts [.inl hr, .inr (.inl hr), hr.elim, .inr (.inr hr)])
  have hlay2 : ∀ t' : Fin 3, t'.val < t.val → ∀ j < (g (113 + 3 * t'.val)).toNat, ∀ i < 16,
      ¬(fun p => σ.own p ∨ scratch st1.data Sr p ∨ False ∨ (st1.data.dmem.get? p).isNone)
        (off (g (112 + 3 * t'.val)) (24 * j) + BitVec.ofNat 64 i) := fun t' ht j hj i hi => by
    obtain ⟨ls, hL, -⟩ := hB.layers t' ht
    obtain ⟨hlt, e⟩ := LayersAt.hdr hL hj hi
    rw [e]
    exact hfr _ (R.blk_not_foot hpre hSr hb.loc hr hla hL.2.2.1 (hL.2.2.2.1.mono fun _ => taken_freed) hlt)
  have hbl2 : ∀ j ≤ a.D, ∀ i < 16,
      ¬(fun p => σ.own p ∨ scratch st1.data Sr p ∨ False ∨ (st1.data.dmem.get? p).isNone)
        (off (g 44) (24 * j) + BitVec.ofNat 64 i) := fun j hj i hi => by
    rw [off, addr_add]
    exact hfr _ (R.blk_not_foot hpre hSr hb.loc hr hla hlv44 (hnew1.mono fun _ => taken_freed) (by omega))
  have hsep2 : XSep a t.val (gC σ641 [(.rax, 60)] [] env st2.data) st2.data :=
    (XSep.frameT hpre hB0 hxl0.built hxl0.sep (fun _ _ => rfl) hso1 fun x h => .inl (hR1 x h)).frame hgo hso2
      hlay2 hbl2
  refine ⟨hce, fresh2_none (Nat.le_of_eq (rfl : (c670 t.val).rs.length = 25)), fun q hq => ?_, fun q hq => ?_,
    hdf2, Base.next (fun j hj => gC_base (by decide) (by decide) hj) hb hdf2,
    ⟨fun t' => ?_, ?_⟩, by rw [hg' 26 (by decide) (by decide) (by decide) (by decide)]; exact hpb.D, hpb.D64,
    by rw [hg' taskG (by decide) (by decide) (by decide) (by decide)]; exact hpb.task, σ',
    RtB.rtCall hpre hSr hb.loc hr hk0 hB hpost hkl hrt2
      (PoolNow.rtCall hpre hSr hb.loc hr hB.rt hB.pool hpost (F := fun _ => True) (fun b hb' _ => hkl b hb')
        (fun _ _ _ _ _ => trivial) (fun _ h => h.elim) (fun _ _ _ => trivial) hrt2) (fun j hj => hg' j ?_ ?_ ?_ ?_),
    ⟨⟨by rw [e44, e58]; exact hxl1.rtCall hpre hSr hb.loc hr hla hpost hkl, by rw [e58]; exact hxl0.even,
      by rw [e72, e58]; exact hxl0.next, by rw [e72]; exact hxl0.le, hsep2⟩,
      ⟨by rw [ehdr, e61]; exact hword (by decide) h8, by rw [ehdr, e62, hlenN]; exact hword (by decide) h16,
        by rw [e84, e62, hlenN]⟩, ?_⟩⟩
  · simp [c670, cB, cut3, cut2] at hq
  · exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [c670, cB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)
  · have ht := t'.isLt
    rw [hg' (420 + t'.val) (by omega) (by omega) (by omega) (by omega),
      hg' (424 + t'.val) (by omega) (by omega) (by omega) (by omega)]
    exact hpb.ones.1 t'
  · rw [hg' 423 (by decide) (by decide) (by decide) (by decide)]
    exact hpb.ones.2
  iterate 4
    · rcases hj with ⟨t'', rfl⟩ | hj
      · fin_cases t'' <;> decide
      · omega
  · rcases hal.2 with ⟨h0, -⟩ | ⟨-, hh, halg, hl'⟩
    · exact .inl (e60.trans h0)
    · have hc : ((gC σ641 [(.rax, 60)] [] env st2.data 62).toNat / 4 +
          (gC σ641 [(.rax, 60)] [] env st2.data 84).toNat + 3) / 4 * 4 = capN := by rw [e62, hlenN, e84, hcapN]
      refine .inr ?_
      simp only [NextBlk]
      rw [hc, e60, ← hrdi', e61, e62, hlenN]
      refine ⟨by rw [hl']; exact List.mem_cons_self .., ⟨hh.1, hh.2.1, fun i hi => ⟨?_, (hh.2.2 i hi).2.1⟩⟩, halg,
        fun i hi hin => ?_, fun b hob i hi hin => ?_⟩
      rotate_right
      · /- `next`'s bytes were the runtime's or not data memory: in no live block `BL` tracks -/
        have hb1 := OldBlk.frame hso2 hlay2 hbl2 ((OldBlk.congr hgo).mp hob)
        have hpos : 0 < b.2 := by unfold InRange at hin; omega
        have hlvb := OldBlk.live hB hxl1 hb1 hpos
        obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hin
        rcases (hh.2.2 i hi).1 with h | h | h
        · exact hla.1 _ hlvb j hj (e ▸ h)
        · have := (hla.2.2 _ hlvb).1 j hj
          rw [← e, Option.isNone_iff_eq_none.mp h] at this
          cases this
        · exact h
      swap
      · /- the current level's scalars were live: none the runtime's, all data memory -/
        rcases hblk with hc0 | ⟨hlq, -⟩
        · unfold InRange at hin
          omega
        have hx : InRange q (24 * cap) (reg st2.data .rax + BitVec.ofNat 64 i) := by
          unfold InRange at hin ⊢
          omega
        obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hx
        rcases (hh.2.2 i hi).1 with h | h | h
        · exact hla.1 _ hlq j hj (e ▸ h)
        · have := (hla.2.2 _ hlq).1 j hj
          rw [← e, Option.isNone_iff_eq_none.mp h] at this
          cases this
        · exact h
      rcases (hh.2.2 i hi).1 with h | h | h
      · exact own_taken hB.rt hB.phdr hB.ps h
      · refine .inl (.inr (.inl ?_))
        cases h0 : m0.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i)
        · rfl
        · have := hk0 _ (by rw [h0]; rfl)
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
      · exact h.elim

end

end

end ProverAsm.Bus.X64.Products.BL
