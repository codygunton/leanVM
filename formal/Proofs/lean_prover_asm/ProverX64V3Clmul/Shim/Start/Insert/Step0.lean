module

public import ProverX64V3Clmul.Shim.Start.Insert.Kit

/-!
# The hint map's `insert`: from the entry to the probe's head

The entry's walk hashes the key (`.LBB22_2`) and reaches the probe's head (`c95`) at group 0, its
ghosts the table's `ctrl` and mask, the hash, `h2`; or `reserve_rehash` (188), dead: the table
has room to grow into (`1 ≤ growth`).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.SipHash (sipU32 sipU32_lt sipHash13)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Isa.IsaRHintInsert (code)

public section

variable [Host] {k : Nat} {c : Ctx}

theorem Ctx.key_toNat (c : Ctx) : c.key.toNat = (reg c.m0 .rdx).toNat % 2 ^ 32 := by
  simp [Ctx.key]

/-- Region `r < 5` of a cut's environment is its base region. -/
theorem At2.base {A : Cut2} (hc : CutOk A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) A P g st) (d : MachineData) {r : Nat} (hr : r < 5) :
    (A.envAt k g d).base r = (((baseRegs c)[r]?).map (·.1)).getD 0 := by
  show (((A.regions g)[r]?).map (·.1)).getD 0 = _
  rw [base_regions hc hA.fixed (At2.g18 hc hA) hr]

/-- The key, EDX's low 32 bits, at any cut. -/
theorem eval_key32 {env : Env} (h3 : env.vars 3 = reg c.m0 .rdx) :
    key32.eval env = BitVec.ofNat 64 c.key.toNat := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.vars 3)).toNat = _
  rw [UnOp.apply, toNat_ext, toNat_low, h3, c.key_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]


/-- **The hash the entry's walk computes**, over the entry's header. -/
theorem eval_sipT (he : Facts c) {env : Env} (h3 : env.vars 3 = reg c.m0 .rdx)
    (hb : env.base 2 = c.hdr) (hmem : env.mem0 = c.m0.dmem) :
    sipT.eval env = BitVec.ofNat 64 c.hs := by
  have e0 : (Sym.load 2 32 8).eval env = c.k0 := by
    rw [load_wordOf, hb, hmem]
    show BitVec.ofNat 64 (fieldOf c.m0.dmem c.hdr 4) = _
    rw [he.k0w, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : (Sym.load 2 40 8).eval env = c.k1 := by
    rw [load_wordOf, hb, hmem]
    show BitVec.ofNat 64 (fieldOf c.m0.dmem c.hdr 5) = _
    rw [he.k1w, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [sipT, insertHash_eq env c.key (eval_key32 h3), e0, e1]
  show _ = BitVec.ofNat 64 (sipHash13 c.k0 c.k1 (u32Bytes c.key)).toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `x >>> 57` of the hash: its top 7 bits. -/
theorem eval_shr57 {env : Env} {x : Sym} {h : Nat} (hx : x.eval env = BitVec.ofNat 64 h)
    (hh : h < 2 ^ 64) :
    (Sym.bin .shr .W64 x (.lit 57)).eval env = BitVec.ofNat 64 (h / 2 ^ 57) := by
  show BinOp.apply .shr .W64 (x.eval env) (BitVec.ofNat 64 57) = _
  rw [BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 57 (by decide), hx]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hh)]

/-- **`h2` in every byte**: the broadcast of the hash's top 7 bits. -/
theorem wbyte_h2 {env : Env} {x : Sym} (hx : x.eval env = BitVec.ofNat 64 c.hs) {q : Nat} (hq : q < 8) :
    wbyte ((rep8 (mkUn .trunc .W8 (.un .trunc .W32 (.bin .shr .W64 x (.lit 57))))).eval env) q =
      (h2 c.hs).toNat := by
  have hh := sipU32_lt c.k0 c.k1 c.key
  rw [eval_rep8, wbyte_rep8 _ hq, toNat_low]
  show (UnOp.apply .trunc .W32 ((Sym.bin .shr .W64 x (.lit 57)).eval env)).toNat % 2 ^ 8 = _
  rw [eval_shr57 hx hh, UnOp.apply, toNat_ext, toNat_low, BitVec.toNat_ofNat, h2_toNat _ hh]
  have : c.hs / 2 ^ 57 < 2 ^ 8 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hh (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)))
  rw [Nat.mod_eq_of_lt (Nat.lt_trans this (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans this (by decide)),
    Nat.mod_eq_of_lt this]

/-- **The entry's step**: to the probe's head at group 0; `reserve_rehash` is dead. -/
theorem step0 (hp : Placed code k) (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) entry (PE c) g st) : Goal k c 0 g st := by
  have hst : st.data = c.m0 := hA.p
  have hh := sipU32_lt c.k0 c.k1 c.key
  have hM := he.M_lt
  set env := entry.envAt k g st.data with henv
  have hb2 : env.base 2 = c.hdr := At2.base cutOk_entry hA st.data (by decide)
  have hb0 : env.base 0 = c.fr := At2.base cutOk_entry hA st.data (by decide)
  have hmem : env.mem0 = c.m0.dmem := by rw [henv, envAt_mem0, hst]
  have h3 : env.vars 3 = reg c.m0 .rdx := hA.fixed.regs .rdx
  have hsip := eval_sipT he h3 hb2 hmem
  refine At2.walk hp hA wE_eq ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `reserve_rehash`: `growth_left` is zero, but the table has room.
    exfalso
    have hz : CmpOp.apply .eq .W64 ((Sym.load 2 16 8).eval env) ((Sym.lit 0).eval env) = true := hc.1
    have hgw : (Sym.load 2 16 8).eval env = BitVec.ofNat 64 c.t.growth := by
      refine load_word ?_
      rw [hb2, hmem]
      exact he.tab.growth
    have hglt : c.t.growth < 2 ^ 64 := by
      have h1 := he.rep.growth
      have h2 := capOf_lt c.t.mask
      simp only [Ctx.M] at hM
      omega
    rw [hgw] at hz
    simp only [CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at hz
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hglt] at this
    have := he.grow
    simp_all
  · -- The probe's head.
    set g' := gOf σE env with hg'
    have e20 : g' 20 = c.ctrl := by
      rw [hg', gOf_given rfl, load_word (v := c.ctrl.toNat) (by rw [hb2, hmem, BitVec.add_zero]; exact he.tab.ptr),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e21 : g' 21 = BitVec.ofNat 64 c.M := by
      rw [hg', gOf_given rfl, load_word (by rw [hb2, hmem]; exact he.tab.mask)]
    have e22 : g' 22 = BitVec.ofNat 64 c.hs := by rw [hg', gOf_given rfl, hsip]
    have e23 : g' 23 = 0#64 := by rw [hg', gOf_given rfl, wE_r9]; rfl
    have e24 : g' 24 = 0#64 := by rw [hg', gOf_given rfl, wE_r10]; rfl
    have e26 : g' 26 = BitVec.ofNat 64 (c.hs / 2 ^ 57) := by
      rw [hg', gOf_given rfl, wE_rcx, Option.getD_some, eval_shr57 hsip hh]
    have e30 : g' 30 = c.ctrl + BitVec.ofNat 64 (c.hs &&& c.M) := by
      rw [hg', gOf_given rfl]
      show BinOp.apply .add .W64 ((Sym.load 2 0 8).eval env)
        (BinOp.apply .and .W64 (sipT.eval env) ((Sym.load 2 8 8).eval env)) = _
      have h20 := e20
      have h21 := e21
      rw [hg', gOf_given rfl] at h20 h21
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h20, h21, hsip, ofNat_and hh (Nat.lt_trans hM (by decide))]
    have e31 : ∀ q < 8, wbyte (g' 31) q = (h2 c.hs).toNat := fun q hq ↦ by
      rw [hg', gOf_given rfl, wE_mm0]
      exact wbyte_h2 hsip hq
    have hand : c.hs &&& c.M ≤ c.M := Nat.and_le_right
    refine .done _ (.inr ⟨1, g', ?_, ?_⟩)
    · refine At2.edge' he cutOk_entry cutOk95 rfl hA hm hpc okE rfl hg'.symm ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact .inl ⟨rfl, by decide⟩
      · exact win_none rfl
      · exact win_one rfl (by rw [e30]; exact he.win_ctrl (by decide) (by omega))
      · exact app_one (Or.inl rfl)
      · intro q hq
        simp only [c95, List.mem_singleton] at hq
        subst hq
        show BinOp.apply .add .W64 (g' 20) (BinOp.apply .and .W64 (g' 22) (g' 21)) =
          (c95.envAt k g' st'.data).base 5 + BitVec.ofInt 64 0
        rw [envAt_base (A := c95) (r := 5) (x := 30) (n := 16) rfl]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [e20, e21, e22, e30, ofNat_and hh (Nat.lt_trans hM (by decide)),
          show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      · intro q hq
        simp [c95] at hq
      · -- The facts at group 0.
        refine ⟨⟨?_, ?_, e20, e21, e26, e31⟩, 0, ⟨?_, Nat.zero_le _, fun _ h ↦ absurd h (by omega),
          .inl ⟨?_, fun _ h ↦ absurd h (by omega)⟩⟩, ?_⟩
        · rw [hm.df]; show st.data.df = false; rw [hst]; exact he.df.df
        · have hso := hm.sameOutside_within hA.wf (edgeOk2_writes okE)
          rw [hmem] at hso
          refine hso.mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
          simp only [List.mem_singleton] at hq
          subst hq
          have hb' : b = c.fr := by
            have := Env.base_eq hb
            rw [← this, hb0]
          rw [hb'] at h1 h2
          rw [he.frW_iff]
          simp only at h1 h2
          omega
        · rw [e23]; rfl
        · rw [e24]; rfl
        · rw [e22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]; rfl
    · simp only [μ, lvl, grpN, e23]
      show (c.M + 1 - 0 / 16) * 262144 + 10 + 196608 < (c.M + 2) * 262144 + 10
      omega

end

end ProverX64V3Clmul.Shim.Start.Insert
