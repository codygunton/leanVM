module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.StartK.WalkC
public import ProverX64V3Clmul.Shim.StartK.PhaseD
public import ProverX64V3Clmul.Shim.StartK.OrCont
public import ProverX64V3Clmul.Shim.StartK.HintsRehash
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.StartK.EntryCuts

/-!
# `start`'s phases D and E: the `pc`s' check and the hint map's walks

The walks of `Shim/StartK/EntryCuts.lean`'s cuts `c63`, `d73`, `e65`, `kR`, `r67`, `rR`, each from
the cut's state with the instructions' `Vec`'s pointer and length bytes known (`OpsPL`). `r67Walk`:
`reserve_rehash` for the lists from the empty table (`HintsRehashSpec`), refused to `errMap`, granted
to `group`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverAsm.Model.Execute (Op)
open ProverX64V3Clmul.Shim (RtNow TodoOk Ctx)
open ProverAsm.Statement.TranscriptTier (InRegions)

set_option Elab.async false

@[expose] public section

/-- A cut's state with the `Vec<Op>`'s pointer and length known. -/
def withPL (A : Cut2) : SState :=
  (A.S.withKnownBytes 0 (slot 152) 8 (.var 34)).withKnownBytes 0 (slot 160) 8 (.var 35)

sym_walk wC63 := run code jt cutsDE c63.i (withPL c63)
sym_walk wD0 := run code jt cutsDE d0.i (withPL d0)
sym_walk wD73 := run code jt cutsDE d73.i (withPL d73)
sym_walk wE65 := run code jt cutsDE e65.i (withPL e65)
sym_walk wKR := run code jt cutsDE kR.i (withPL kR)
sym_walk wR67 := run code jt cutsDE r67.i (withPL r67)
sym_walk wRR := run code jt cutsDE rR.i (withPL rR)

/-- Into `d0` from `c63`: record `0`'s first word. -/
def σC0 : List (Nat × Sym) := σOf d0 wC63.S1 ++ [(147, .var 103)]

/-- Into `d73` from `d0`: record `1`'s first word. -/
def σ0L : List (Nat × Sym) := σOf d73 wD0.S2 ++ [(147, .bin .add .W64 (.var 103) (.lit 88))]

/-- Into `d73` from `d73`: record `i + 1`'s first word. -/
def σLL : List (Nat × Sym) :=
  σOf d73 wD73.S2 ++ [(147, .bin .add .W64 (.var 103) (rg wD73.S2 .rsi))]

/-- The areas' words `group` holds, as phases B to E keep them (`bW`). -/
def σAreas : List (Nat × Sym) :=
  [(36, .var 111), (37, .var 110), (38, .var 113), (39, .var 112), (40, .var 115), (41, .var 114),
    (42, .var 105)]

/-- Into `group` from `kR` (no list): the empty table, the keys, the areas. -/
def σKG : List (Nat × Sym) := σOf group wKR.S0 ++ σAreas

/-- Into `group` from `rR`: the areas. -/
def σRG : List (Nat × Sym) := σOf group wRR.S0 ++ σAreas

/-- Into `rR` from `r67`: the keys' words. -/
def σ67R : List (Nat × Sym) := σOf rR wR67.S0 ++ [(48, .var 144), (49, .var 145)]

/-- `reserve_rehash`'s result: RAX, the table's four words. -/
def rrM : List (Nat × Nat × Nat) := [(0, 616, 44), (0, 624, 45), (0, 632, 46), (0, 640, 47)]


section
variable [Host] {c : SC}

/-! ## Values at the leaves -/

/-- Ghosts below `n` an edge keeps. -/
theorem gOf_range {σ : List (Nat × Sym)} {env : Env} {n : Nat}
    (hσ : (List.range n).all (fun k ↦ decide (sv σ k = .var k)) = true) {k : Nat} (hk : k < n) :
    gOf σ env k = env.vars k := by
  have := List.all_eq_true.mp hσ k (List.mem_range.mpr hk)
  show (sv σ k).eval env = _
  rw [of_decide_eq_true this]
  rfl

theorem ev_ult (env : Env) (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval env = BitVec.ult (a.eval env) (b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]

theorem ev_eqW64 (env : Env) (a b : Sym) :
    (SBool.cmp .eq .W64 a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rfl

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, toNat_ofNat_lt ha, toNat_ofNat_lt hb]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this
  · rintro rfl
    rfl

/-- `setne` merged into a byte, zero-extended: the bit. -/
theorem zext_bit (env : Env) (x : Sym) (b : SBool) :
    (Sym.un (.zext .W8) .W32 (.bin .merge .W8 x (.ite b (.lit 1) (.lit 0)))).eval env =
      if b.eval env then 1#64 else 0#64 := by
  have h := lo_merge env x (.ite b (.lit 1) (.lit 0))
  rw [lo_ite] at h
  show UnOp.apply (.zext Width.W8) Width.W32 ((Sym.bin .merge .W8 x (.ite b (.lit 1) (.lit 0))).eval env) = _
  simp only [UnOp.apply]
  rw [h]
  cases b.eval env <;> rfl

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul]

/-! ## Every instruction decoded, past a leaf -/

theorem hints_lt (h : SHyp c) : c.A.hints.length < 2 ^ 32 := (area_ok h (j := 1) (by decide)).1

theorem g102 {g : Nat → BitVec 64} (hg : GA c 8 8 g) : g 102 = BitVec.ofNat 64 c.A.hints.length :=
  hg.1 1 (by decide)

theorem g103 {g : Nat → BitVec 64} (hg : GA c 8 8 g) (hne : c.A.hints ≠ []) :
    g 103 = BitVec.ofNat 64 c.pH := by
  rw [show g 103 = g (101 + 2 * 1) from rfl, hg.2 1 (by decide)]
  have : c.A.hints.length ≠ 0 := fun h0 ↦ hne (List.length_eq_zero_iff.mp h0)
  simp [SC.aptr, areaPtr, SC.cnt, SC.ptr, hdrW, this]

/-- **`PC63` past a leaf** writing only the frame, `res` or the output's words, not the `Vec`'s
pointer and length, the ghosts below `120` kept. -/
theorem pc63_leaf (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A P g s) (hJ : PC63 c g s.data)
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hlim : limOk A dirty0 = true) (hfw : ∀ o < 16, findWrite 0 (slot 152 + o) S.mem = none)
    (hsame : ∀ a, ¬ InLim (A.envAt c.k g s.data) dirty0 a → s1.data.dmem.get? a = s.data.dmem.get? a)
    (hb1 : SBase c (nameOpBlocks g) s1.data) {g' : Nat → BitVec 64} (he : ∀ k, k < 120 → g' k = g k) :
    PC63 c g' s1.data := by
  obtain ⟨prog, hmp, hmp', hlen, hb, hN, hg, h33, hcap, hov, hpl⟩ := hJ
  have hblk : ∀ b ∈ nameOpBlocks g, ∀ i < b.2,
      s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hbm i hi ↦ todo_same h hrs hA hb hlim hsame hbm hi
  have hN1 : NamesVec c s1.data.dmem g c.A.names := by
    refine hN.frame (fun i hi ↦ ?_) fun p hp hm0 ↦ by rw [hb1.2.2.1 p hp hm0, hb.2.2.1 p hp hm0]
    have hn0 : (g 30).toNat ≠ 0 := by rw [hN.2.1]; omega
    have := hblk (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat)
      (by simp [nameOpBlocks, vecBlock, hn0]) i (by simp only; rw [hN.2.1]; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hov1 : OpsVec s1.data.dmem g prog := hov.frame fun h0 i hi ↦
    hblk (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat) (by simp [nameOpBlocks, vecBlock, h0]) i hi
  have hpl1 : OpsPL c s1.data.dmem g := fun i hi ↦ by
    refine ⟨?_, ?_⟩
    · rw [leaf_frame hA0 hA hm (by simp only [slot, fsz]; omega) (hfw i (by omega))]
      exact (hpl i hi).1
    · rw [show slot 160 + i = slot 152 + (8 + i) by simp only [slot]; omega,
        leaf_frame hA0 hA hm (by simp only [slot, fsz]; omega) (hfw _ (by omega)),
        show slot 152 + (8 + i) = slot 160 + i by simp only [slot]; omega]
      exact (hpl i hi).2
  exact ⟨prog, hmp, OpsJ.congr ⟨hmp', hlen, hb1, hN1, hg, h33, hcap, hov1, hpl1⟩ he⟩

/-- The count of instructions, the `Vec`'s length (ghost `35`). -/
theorem g35 (h : SHyp c) {g : Nat → BitVec 64} {d : MachineData} (hJ : PC63 c g d) :
    g 35 = BitVec.ofNat 64 c.A.instructions.length := by
  obtain ⟨prog, -, -, hlen, -, -, -, -, -, hov, -⟩ := hJ
  have hlt := instrs_lt h
  apply BitVec.eq_of_toNat_eq
  rw [hov.1, hlen, toNat_ofNat_lt (by omega)]

theorem prog_len {g : Nat → BitVec 64} {d : MachineData} (hJ : PC63 c g d) :
    ∃ prog, c.A.instructions.mapM decodeOp = .ok prog ∧ prog.length = c.A.instructions.length ∧
      SBase c (nameOpBlocks g) d := by
  obtain ⟨prog, hmp, -, hlen, hb, -⟩ := hJ
  exact ⟨prog, hmp, hlen, hb⟩

/-- Record `i`'s `pc`, region 6 of a cut at its first word. -/
theorem rec_load (h : SHyp c) {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {todo : List HeapBlock}
    (hb : SBase c todo d) {i : Nat} (hi : i < c.A.hints.length)
    (h6 : (A.envAt c.k g d).base 6 = BitVec.ofNat 64 (c.pH + 88 * i)) :
    (A.envAt c.k g d).load 6 0 8 = BitVec.ofNat 64 (pcOf (c.A.hints.getD i [])) := by
  rw [load8, h6]
  have := rec_word h hb (i := i) (j := 0) (by omega)
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.drop_eq_getElem_cons hi,
    List.getD_cons_zero, ← List.getD_eq_getElem _ [] hi] at this
  show BitVec.ofNat 64 (wordOf d.dmem (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 0) 8) = _
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, this]

theorem hpc_lt (h : SHyp c) {i : Nat} (hi : i < c.A.hints.length) :
    pcOf (c.A.hints.getD i []) < 2 ^ 64 := by
  obtain ⟨-, hw, -⟩ := hint_word h (k := 11 * i + 0) (by omega)
  rw [flatten_get (hints_len h.input) hi (by omega)] at hw
  rw [pcOf, ← hw]
  exact ProverX64V3Clmul.Shim.Drop.Hints.wordOf_lt _ _ 8

/-- Record `i`'s first word as region 6 of a cut: not wrapping, the input's. -/
theorem rec6 (h : SHyp c) {i : Nat} (hi : i < c.A.hints.length) :
    NoWrap (BitVec.ofNat 64 (c.pH + 88 * i)) 8 ∧ ∀ t < 8,
      c.R (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 t) ∧
        (c.m0.dmem.get? (BitVec.ofNat 64 (c.pH + 88 * i) + BitVec.ofNat 64 t)).isSome := by
  have hl := (rec_byte h hi (t := 0) (by decide)).2.2
  refine ⟨?_, fun t ht ↦ ⟨(rec_byte h hi (t := t) (by omega)).1, (rec_byte h hi (t := t) (by omega)).2.1⟩⟩
  unfold NoWrap
  rw [toNat_ofNat_lt (by omega)]
  omega

/-! ## From `c63` -/

/-- Into `d0` or `d73`: record `i`'s first word, region 6. -/
theorem into_rec (h : SHyp c) {A B : Cut2} (hrs : A.rs.take 6 = baseRs) (hB0 : B.rs.take 6 = baseRs)
    (hBl : B.rs.length = 7) (hro : 6 ∈ B.ro) (hro' : 2 ∈ B.ro ∧ 4 ∈ B.ro ∧ 5 ∈ B.ro)
    (hborn : 6 ∉ B.born) (hbd : B.bounds = []) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A P g s) {todo : List HeapBlock} (hb : SBase c todo s.data)
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + B.i)) {σs : List (Nat × Sym)}
    (hok : edgeOk2 σs A B 6 S dirty0 = true) (hlim : limOk A dirty0 = true)
    (hcv : (A.dirty ++ dirty0).all (covered σs [] A B) = true) {i : Nat}
    (hi : i < c.A.hints.length)
    (h6 : (B.regions (gOf σs (A.envAt c.k g s.data)))[6]? = some (BitVec.ofNat 64 (c.pH + 88 * i), 8))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data) =
      (B.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : SBase c todo s1.data →
      (∀ a, ¬ InLim (A.envAt c.k g s.data) dirty0 a → s1.data.dmem.get? a = s.data.dmem.get? a) →
      P' (gOf σs (A.envAt c.k g s.data)) s1.data) :
    AtS c B P' (gOf σs (A.envAt c.k g s.data)) s1 := by
  have hw : writesWithin S dirty0 = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  obtain ⟨-, hk, -⟩ := leaf_base h h.got hrs hA hm hw hlim hb
  have hσ : σs.all (fun q ↦ decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1.1.1
  have hfx : Fixed c.m0 fsz (gOf σs (A.envAt c.k g s.data)) :=
    hA.fixed.of_low fun j hj ↦ by simp only [gOf, fixed_sv hσ hj]; rfl
  obtain ⟨hnw, hR⟩ := rec6 h hi
  exact edge_step h hrs hA hb hm hpc hok hlim hcv
    (fresh2_R h hB0 hBl hro hro' hborn hfx hk h6 (by decide) hnw hR) hal
    (fun q hq ↦ by rw [hbd] at hq; cases hq) hP


/-- Into `errOps`: a failure with the status `st`, the blocks kept. -/
theorem to_errOps (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) (hb : SBase c (nameOpBlocks g) s.data) {S : SState} {s1 : MachineState}
    (hm : Match (A.envAt c.k g s.data) S s1.data) (hpc : s1.pc = Host.addrOf (c.k + errOps.i))
    {σs : List (Nat × Sym)} (hok : edgeOk2 σs A errOps 6 S dirty0 = true)
    (hlim : limOk A dirty0 = true) (hcv : (A.dirty ++ dirty0).all (covered σs [] A errOps) = true)
    (hlow : (List.range 4).all (fun k ↦ decide (sv σs ([30, 31, 33, 34].getD k 0) =
      .var ([30, 31, 33, 34].getD k 0))) = true) {o : List Bool}
    {st : Nat} (hL : Leads (start c.hd c.ct) o (fail st))
    (h29 : (gOf σs (A.envAt c.k g s.data) 29).toNat = st) (hst : st < 2 ^ 32)
    (hs : st ≠ ProverAsm.Model.Shim.allocFailed := by decide) :
    AtS c errOps (PErrOps c) (gOf σs (A.envAt c.k g s.data)) s1 := by
  have hnb : nameOpBlocks (gOf σs (A.envAt c.k g s.data)) = nameOpBlocks g := by
    unfold nameOpBlocks
    have hs : ∀ j < 4, gOf σs (A.envAt c.k g s.data) ([30, 31, 33, 34].getD j 0) =
        g ([30, 31, 33, 34].getD j 0) := fun j hj ↦ by
      show (sv σs _).eval _ = _
      rw [of_decide_eq_true (List.all_eq_true.mp hlow j (List.mem_range.mpr hj))]
      rfl
    rw [show (30 : Nat) = [30, 31, 33, 34].getD 0 0 from rfl, hs 0 (by decide),
      show (31 : Nat) = [30, 31, 33, 34].getD 1 0 from rfl, hs 1 (by decide),
      show (33 : Nat) = [30, 31, 33, 34].getD 2 0 from rfl, hs 2 (by decide),
      show (34 : Nat) = [30, 31, 33, 34].getD 3 0 from rfl, hs 3 (by decide)]
  exact edge_step h hrs hA hb hm hpc hok hlim hcv (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq) fun hb1 _ ↦ ⟨o, st, ⟨hL, fun he ↦ absurd he hs⟩, h29, hst, by rw [hnb]; exact hb1⟩

/-- Into `e65`: `lists` lists counted. -/
theorem to_e65 (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A P g s) (hJ : PC63 c g s.data)
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + e65.i)) {σs : List (Nat × Sym)}
    (hok : edgeOk2 σs A e65 6 S dirty0 = true) (hlim : limOk A dirty0 = true)
    (hcv : (A.dirty ++ dirty0).all (covered σs [] A e65) = true)
    (hfw : ∀ o < 16, findWrite 0 (slot 152 + o) S.mem = none)
    (hlow : (List.range 120).all (fun k ↦ decide (sv σs k = .var k)) = true) {lists : Nat}
    (hle : lists ≤ c.A.hints.length)
    (hchk : checkPcs c.A.instructions.length c.A.hints none 0 = pure lists)
    (h140 : gOf σs (A.envAt c.k g s.data) 140 = BitVec.ofNat 64 lists) :
    AtS c e65 (PE65 c) (gOf σs (A.envAt c.k g s.data)) s1 := by
  obtain ⟨-, -, -, hb⟩ := prog_len hJ
  exact edge_step h hrs hA hb hm hpc hok hlim hcv (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq) fun hb1 hsame ↦ ⟨pc63_leaf h hrs hA0 hA hJ hm hlim hfw hsame hb1
      fun k hk ↦ gOf_range hlow hk, lists, hle, hchk, h140⟩

/-- Into `d73` at record `i`. -/
theorem to_d73 (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A P g s) (hJ : PC63 c g s.data)
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + d73.i)) {σs : List (Nat × Sym)}
    (hok : edgeOk2 σs A d73 6 S dirty0 = true) (hlim : limOk A dirty0 = true)
    (hcv : (A.dirty ++ dirty0).all (covered σs [] A d73) = true)
    (hfw : ∀ o < 16, findWrite 0 (slot 152 + o) S.mem = none)
    (hlow : (List.range 120).all (fun k ↦ decide (sv σs k = .var k)) = true) {i lists : Nat}
    (hi1 : 1 ≤ i) (hi : i < c.A.hints.length) (hle : lists ≤ i)
    (hchk : checkPcs c.A.instructions.length c.A.hints none 0 =
      checkPcs c.A.instructions.length (c.A.hints.drop i) (some (pcOf (c.A.hints.getD (i - 1) [])))
        lists)
    (h140 : gOf σs (A.envAt c.k g s.data) 140 = BitVec.ofNat 64 lists)
    (h141 : gOf σs (A.envAt c.k g s.data) 141 = BitVec.ofNat 64 (88 * i))
    (h142 : gOf σs (A.envAt c.k g s.data) 142 = BitVec.ofNat 64 (88 * c.A.hints.length))
    (h143 : gOf σs (A.envAt c.k g s.data) 143 = BitVec.ofNat 64 (pcOf (c.A.hints.getD (i - 1) [])))
    (h147 : gOf σs (A.envAt c.k g s.data) 147 = BitVec.ofNat 64 (c.pH + 88 * i)) :
    AtS c d73 (PD73 c i) (gOf σs (A.envAt c.k g s.data)) s1 := by
  obtain ⟨-, -, -, hb⟩ := prog_len hJ
  have hg : GA c 8 8 g := by obtain ⟨_, _, _, _, _, _, hg, _⟩ := hJ; exact hg
  have hne : c.A.hints ≠ [] := fun h0 ↦ by rw [h0] at hi; exact Nat.not_lt_zero _ hi
  refine into_rec h hrs rfl rfl (by decide) ⟨by decide, by decide, by decide⟩ (by decide) rfl hA hb
    hm hpc hok hlim hcv hi (by show some (gOf σs (A.envAt c.k g s.data) 147, 8) = _; rw [h147])
    (fun q hq ↦ ?_) fun hb1 hsame ↦ ⟨pc63_leaf h hrs hA0 hA hJ hm hlim hfw hsame hb1
      fun k hk ↦ gOf_range hlow hk, hi1, hi, lists, hle, hchk, h140, h141, h142, h143, h147⟩
  simp only [d73, mk, List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (gOf σs (A.envAt c.k g s.data) 103) (gOf σs (A.envAt c.k g s.data) 141) =
    (d73.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data).base 6 + BitVec.ofInt 64 0
  rw [Env.base_eq (n := 8) (b := gOf σs (A.envAt c.k g s.data) 147) rfl,
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, gOf_range hlow (k := 103) (by decide),
    h141, h147]
  show BinOp.apply .add .W64 (g 103) _ = _
  rw [g103 hg hne, add_ofNat]

/-! ## The walks -/

/-- **`c63`'s walk**: no hint record to `e65`; else to `d0`. -/
theorem stepC63 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kE : ∀ g s, AtS c e65 (PE65 c) g s → Eventually (step1 Host.exe) Q s)
    (kD : ∀ g s, AtS c d0 (PD0 c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c c63 (PC63 c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : c63.rs.take 6 = baseRs := rfl
  have hJ := hA.p
  obtain ⟨-, -, -, hb⟩ := prog_len hJ
  obtain ⟨-, -, -, -, -, -, hg, -, -, -, hpl⟩ := hJ
  have hb0 : (c63.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (c63.envAt c.k g s.data) (withPL c63) s.data :=
    (hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1).withKnownBytes
      fun i hi ↦ by rw [hb0]; exact (hpl i hi).2
  have hlt := hints_lt h
  have e102 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 102) (.var 102)) (.lit 0)).eval
      (c63.envAt c.k g s.data) = decide (c.A.hints.length = 0) := by
    rw [ev_eq0]
    show decide (g 102 = 0#64) = _
    rw [g102 hg]
    simp only [ofNat_eq0_iff (show c.A.hints.length < 2 ^ 64 by omega)]
  refine walk_then hp wC63 hA.wf ⟨trivial, trivial, trivial⟩ hA.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No hint record: to `e65`, no list.
    have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 102) (.var 102)) (.lit 0)).eval
        (c63.envAt c.k g s.data) = true := hc.1
    rw [e102, decide_eq_true_iff] at e
    have hnil : c.A.hints = [] := List.length_eq_zero_iff.mp e
    refine kE _ s1 (to_e65 h hrs rfl hA hA.p hm hpc (σs := σOf e65 wC63.S0) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (lists := 0) (by omega)
      (by rw [hnil, checkPcs_nil]) ?_)
    show (sv (σOf e65 wC63.S0) 140).eval _ = _
    rw [show sv (σOf e65 wC63.S0) 140 = .lit 0 by decide +kernel]
    rfl
  · -- Record `0`: to `d0`.
    have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 102) (.var 102)) (.lit 0)).eval
        (c63.envAt c.k g s.data) = false := hc.1
    rw [e102, decide_eq_false_iff_not] at e
    have hne : c.A.hints ≠ [] := fun h0 ↦ e (by rw [h0]; rfl)
    have hi0 : 0 < c.A.hints.length := List.length_pos_iff.mpr hne
    have hσ : (List.range 120).all (fun k ↦ decide (sv σC0 k = .var k)) = true := by decide +kernel
    have h147 : gOf σC0 (c63.envAt c.k g s.data) 147 = BitVec.ofNat 64 (c.pH + 88 * 0) := by
      show (sv σC0 147).eval _ = _
      rw [show sv σC0 147 = .var 103 by decide +kernel]
      exact g103 hg hne
    refine kD _ s1 (into_rec (A := c63) (B := d0) h hrs rfl rfl (by decide) ⟨by decide, by decide, by decide⟩ (by decide)
      rfl hA hb hm hpc (σs := σC0) (by decide +kernel) (by decide +kernel) (by decide +kernel) hi0
      (by show some (gOf σC0 (c63.envAt c.k g s.data) 147, 8) = _; rw [h147]) (fun q hq ↦ ?_)
      fun hb1 hsame ↦ ⟨pc63_leaf h hrs rfl hA hA.p hm (by decide +kernel) (by decide +kernel) hsame
        hb1 fun k hk ↦ gOf_range hσ hk, hne, h147⟩)
    simp only [d0, mk, List.mem_singleton] at hq
    subst hq
    show gOf σC0 (c63.envAt c.k g s.data) 103 =
      (d0.envAt c.k (gOf σC0 (c63.envAt c.k g s.data)) s1.data).base 6 + BitVec.ofInt 64 0
    rw [Env.base_eq (n := 8) (b := gOf σC0 (c63.envAt c.k g s.data) 147) rfl,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, gOf_range hσ (k := 103) (by decide),
      h147]
    exact g103 hg hne

/-- The `pc` check's condition at a record: below the count of instructions. -/
theorem ev_pc_len {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (h : SHyp c)
    (hJ : PC63 c g d) {i : Nat} (hi : i < c.A.hints.length)
    (hload : (A.envAt c.k g d).load 6 0 8 = BitVec.ofNat 64 (pcOf (c.A.hints.getD i []))) :
    (SBool.cmp .ult .W64 (.load 6 0 8) (.var 35)).eval (A.envAt c.k g d) =
      decide (pcOf (c.A.hints.getD i []) < c.A.instructions.length) := by
  rw [ev_ult, show (Sym.load 6 0 8).eval (A.envAt c.k g d) = (A.envAt c.k g d).load 6 0 8 from rfl,
    show (Sym.var 35).eval (A.envAt c.k g d) = g 35 from rfl, hload, g35 h hJ,
    ult_ofNat (hpc_lt h hi) (by have := instrs_lt h; omega)]

/-- Record `i`'s `pc`, `checkPcs`'s view. -/
theorem pcOf_getD {i : Nat} (hi : i < c.A.hints.length) :
    pcOf (c.A.hints.getD i []) = c.A.hints[i].getD 0 0 := by
  rw [List.getD_eq_getElem _ _ hi]

/-- **`d0`'s walk**: record `0`'s `pc` past the instructions to `errOps`; else one record to `e65`,
more to `d73`. -/
theorem stepD0 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kO : ∀ g s, AtS c errOps (PErrOps c) g s → Eventually (step1 Host.exe) Q s)
    (kE : ∀ g s, AtS c e65 (PE65 c) g s → Eventually (step1 Host.exe) Q s)
    (kL : ∀ g s, AtS c d73 (PD73 c 1) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c d0 (PD0 c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : d0.rs.take 6 = baseRs := rfl
  obtain ⟨hJ, hne, h147⟩ := hA.p
  have hJ0 := hJ
  obtain ⟨prog, hmp, hplen, hb⟩ := prog_len hJ
  obtain ⟨-, -, -, -, -, -, hg, -, -, -, hpl⟩ := hJ
  have hb0 : (d0.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (d0.envAt c.k g s.data) (withPL d0) s.data :=
    (hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1).withKnownBytes
      fun i hi ↦ by rw [hb0]; exact (hpl i hi).2
  have hlt := hints_lt h
  have hi0 : 0 < c.A.hints.length := List.length_pos_iff.mpr hne
  obtain ⟨r, rs, hrr⟩ := List.exists_cons_of_ne_nil hne
  have hb6 : (d0.envAt c.k g s.data).base 6 = BitVec.ofNat 64 (c.pH + 88 * 0) :=
    (Env.base_eq (n := 8) (b := g 147) rfl).trans h147
  have hload := rec_load h hb hi0 hb6
  have hpc0 : pcOf (c.A.hints.getD 0 []) = r.getD 0 0 := by rw [hrr]; rfl
  have hult := ev_pc_len h hJ0 hi0 hload
  have e1 : (SBool.cmp .eq .W64 (.var 102) (.lit 1)).eval (d0.envAt c.k g s.data) =
      decide (c.A.hints.length = 1) := by
    rw [ev_eqW64]
    show decide (g 102 = BitVec.ofNat 64 1) = _
    rw [g102 hg]
    simp only [ofNat_inj (show c.A.hints.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  have hpl' : prog.length = c.A.instructions.length := hplen
  refine walk_then hp wD0 hA.wf ⟨trivial, trivial, trivial, trivial⟩ hA.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Past the instructions: `BAD_INPUT`.
    have e : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 35)).not.eval (d0.envAt c.k g s.data) = true :=
      hc.1
    rw [ev_not, hult] at e
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Nat.not_lt] at e
    have hchk : checkPcs prog.length c.ct.hints none 0 = fail badInput := by
      show checkPcs prog.length c.A.hints none 0 = _
      rw [hrr, checkPcs_err (Or.inl (by rw [hpl', ← hpc0]; exact e))]
    exact kO _ s1 (to_errOps h hrs hA hb hm hpc (σs := σOf errOps wD0.S0) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (leads_pcs_err h hmp hchk)
      (by show ((sv (σOf errOps wD0.S0) 29).eval _).toNat = _
          rw [show sv (σOf errOps wD0.S0) 29 = .lit 1 by decide +kernel]; rfl) (by decide))
  · -- One record: to `e65`, one list.
    have e : (SBool.cmp .eq .W64 (.var 102) (.lit 1)).eval (d0.envAt c.k g s.data) = true := hc.1
    rw [e1, decide_eq_true_iff] at e
    have e' : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 35)).not.eval (d0.envAt c.k g s.data) =
      false := hc.2.1
    rw [ev_not, hult] at e'
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_iff] at e'
    have hrs0 : rs = [] := by
      have := congrArg List.length hrr
      rw [e, List.length_cons] at this
      exact List.length_eq_zero_iff.mp (by omega)
    refine kE _ s1 (to_e65 h hrs rfl hA hJ0 hm hpc (σs := σOf e65 wD0.S1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (lists := 1) (by omega) ?_ ?_)
    · have hok : ¬ (c.A.instructions.length ≤ r.getD 0 0 ∨
          (none : Option Nat).elim false (r.getD 0 0 < ·)) := by
        simp only [Option.elim, Bool.false_eq_true, or_false, Nat.not_le]
        rw [← hpc0]
        exact e'
      rw [hrr, hrs0, checkPcs_ok hok, checkPcs_nil]
      rfl
    · show (sv (σOf e65 wD0.S1) 140).eval _ = _
      rw [show sv (σOf e65 wD0.S1) 140 = .lit 1 by decide +kernel]
      rfl
  · -- More records: to `d73` at record `1`.
    have e : (SBool.cmp .eq .W64 (.var 102) (.lit 1)).eval (d0.envAt c.k g s.data) = false := hc.1
    rw [e1, decide_eq_false_iff_not] at e
    have e' : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 35)).not.eval (d0.envAt c.k g s.data) =
      false := hc.2.1
    rw [ev_not, hult] at e'
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_iff] at e'
    have hσ : (List.range 120).all (fun k ↦ decide (sv σ0L k = .var k)) = true := by decide +kernel
    have hsv : sv σ0L 140 = .lit 1 ∧ sv σ0L 141 = .lit 88 ∧
        sv σ0L 142 = .bin .mul .W64 (.var 102) (.lit 88) ∧ sv σ0L 143 = .load 6 0 8 ∧
        sv σ0L 147 = .bin .add .W64 (.var 103) (.lit 88) := by decide +kernel
    refine kL _ s1 (to_d73 h hrs rfl hA hJ0 hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hσ (i := 1) (lists := 1) le_rfl (by omega) le_rfl ?_
      ?_ ?_ ?_ ?_ ?_)
    · have hok : ¬ (c.A.instructions.length ≤ r.getD 0 0 ∨
          (none : Option Nat).elim false (r.getD 0 0 < ·)) := by
        simp only [Option.elim, Bool.false_eq_true, or_false, Nat.not_le]
        rw [← hpc0]
        exact e'
      rw [hrr, checkPcs_ok hok]
      simp only [List.drop_one, List.tail_cons, Nat.sub_self, List.getD_cons_zero, pcOf, reduceCtorEq,
        ↓reduceIte, Nat.zero_add]
    · show (sv σ0L 140).eval _ = _
      rw [hsv.1]; rfl
    · show (sv σ0L 141).eval _ = _
      rw [hsv.2.1]; rfl
    · show (sv σ0L 142).eval _ = _
      rw [hsv.2.2.1]
      show BinOp.apply .mul .W64 (g 102) (BitVec.ofNat 64 88) = _
      rw [g102 hg, mul_ofNat, Nat.mul_comm]
    · show (sv σ0L 143).eval _ = _
      rw [hsv.2.2.2.1]
      exact hload
    · show (sv σ0L 147).eval _ = _
      rw [hsv.2.2.2.2]
      show BinOp.apply .add .W64 (g 103) (BitVec.ofNat 64 88) = _
      rw [g103 hg hne, add_ofNat]


/-- `88 (i + 1)` against `88 n`: the last record exactly when equal. -/
theorem ev_last (h : SHyp c) {env : Env} {i : Nat} (hi : i < c.A.hints.length)
    (h141 : env.vars 141 = BitVec.ofNat 64 (88 * i))
    (h142 : env.vars 142 = BitVec.ofNat 64 (88 * c.A.hints.length)) :
    (SBool.cmp .eq .W64 (.var 142) (.bin .add .W64 (.lit 88) (.var 141))).eval env =
      decide (i + 1 = c.A.hints.length) := by
  have hlt := hints_lt h
  rw [ev_eqW64]
  show decide (env.vars 142 = BinOp.apply .add .W64 (BitVec.ofNat 64 88) (env.vars 141)) = _
  rw [h141, h142, add_ofNat, decide_eq_decide, ofNat_inj (by omega) (by omega)]
  omega

/-- **`d73`'s walk** at record `i`: its `pc` past the instructions or below the last, to `errOps`;
else, counted, on to record `i + 1` or past the last to `e65`. -/
theorem stepD73 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop} {i : Nat}
    (kO : ∀ g s, AtS c errOps (PErrOps c) g s → Eventually (step1 Host.exe) Q s)
    (kE : ∀ g s, AtS c e65 (PE65 c) g s → Eventually (step1 Host.exe) Q s)
    (kL : ∀ g s, AtS c d73 (PD73 c (i + 1)) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c d73 (PD73 c i) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : d73.rs.take 6 = baseRs := rfl
  obtain ⟨hJ, hi1, hi, lists, hle, hchk, h140, h141, h142, h143, h147⟩ := hA.p
  have hJ0 := hJ
  obtain ⟨prog, hmp, hplen, hb⟩ := prog_len hJ
  obtain ⟨-, -, -, -, -, -, hg, -, -, -, hpl⟩ := hJ
  have hb0 : (d73.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (d73.envAt c.k g s.data) (withPL d73) s.data :=
    (hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1).withKnownBytes
      fun i hi ↦ by rw [hb0]; exact (hpl i hi).2
  have hlt := hints_lt h
  have hne : c.A.hints ≠ [] := fun h0 ↦ by rw [h0] at hi; exact Nat.not_lt_zero _ hi
  have hb6 : (d73.envAt c.k g s.data).base 6 = BitVec.ofNat 64 (c.pH + 88 * i) :=
    (Env.base_eq (n := 8) (b := g 147) rfl).trans h147
  have hload := rec_load h hb hi hb6
  have hult := ev_pc_len h hJ0 hi hload
  have hprev : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 143)).eval (d73.envAt c.k g s.data) =
      decide (pcOf (c.A.hints.getD i []) < pcOf (c.A.hints.getD (i - 1) [])) := by
    rw [ev_ult, show (Sym.load 6 0 8).eval (d73.envAt c.k g s.data) =
        (d73.envAt c.k g s.data).load 6 0 8 from rfl,
      show (Sym.var 143).eval (d73.envAt c.k g s.data) = g 143 from rfl, hload, h143,
      ult_ofNat (hpc_lt h hi) (hpc_lt h (by omega))]
  have hlast := ev_last h (env := d73.envAt c.k g s.data) hi h141 h142
  -- The model's step at record `i`.
  have hdrop : c.A.hints.drop i = c.A.hints[i] :: c.A.hints.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hpci := pcOf_getD (c := c) hi
  have hbad : ∀ (hb : c.A.instructions.length ≤ pcOf (c.A.hints.getD i []) ∨
      pcOf (c.A.hints.getD i []) < pcOf (c.A.hints.getD (i - 1) [])),
      Leads (start c.hd c.ct) [true, true] (fail badInput) := fun hb ↦ by
    refine leads_pcs_err h hmp ?_
    show checkPcs prog.length c.A.hints none 0 = _
    rw [hplen, hchk, hdrop, checkPcs_err]
    rw [← hpci]
    rcases hb with hb | hb
    · exact .inl hb
    · exact .inr (by simp only [Option.elim]; exact decide_eq_true hb)
  -- The count past record `i`.
  have hcnt : ∀ σs : List (Nat × Sym), sv σs 140 = .bin .add .W64 (.un (.zext .W8) .W32
      (.bin .merge .W8 (.var 143) (.ite (SBool.cmp .eq .W64 (.load 6 0 8) (.var 143)).not
        (.lit 1) (.lit 0)))) (.var 140) →
      gOf σs (d73.envAt c.k g s.data) 140 = BitVec.ofNat 64 (lists +
        if some (pcOf (c.A.hints.getD (i - 1) [])) = some (pcOf (c.A.hints.getD i [])) then 0 else 1) :=
    fun σs hs ↦ by
      show (sv σs 140).eval _ = _
      rw [hs]
      show BinOp.apply .add .W64 ((Sym.un (.zext .W8) .W32 _).eval _) (g 140) = _
      rw [zext_bit, ev_not, ev_eqW64, h140,
        show (Sym.load 6 0 8).eval (d73.envAt c.k g s.data) = (d73.envAt c.k g s.data).load 6 0 8
          from rfl, show (Sym.var 143).eval (d73.envAt c.k g s.data) = g 143 from rfl, hload, h143]
      simp only [ofNat_inj (hpc_lt h hi) (hpc_lt h (show i - 1 < c.A.hints.length by omega)),
        Option.some.injEq]
      generalize pcOf (c.A.hints.getD i []) = x
      generalize pcOf (c.A.hints.getD (i - 1) []) = y
      by_cases he : y = x
      · subst he
        simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, add_ofNat, Nat.add_comm]
      · have h1 : (x = y) = False := propext ⟨fun e ↦ he e.symm, False.elim⟩
        have h2 : (y = x) = False := propext ⟨he, False.elim⟩
        simp only [h1, h2, decide_false, Bool.not_false, ↓reduceIte]
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add_ofNat, Nat.add_comm]
  refine walk_then hp wD73 hA.wf ⟨trivial, trivial, trivial, trivial, trivial⟩ hA.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Past the instructions.
    have e : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 35)).not.eval (d73.envAt c.k g s.data) = true :=
      hc.1
    rw [ev_not, hult] at e
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Nat.not_lt] at e
    exact kO _ s1 (to_errOps h hrs hA hb hm hpc (σs := σOf errOps wD73.S0) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (hbad (.inl e))
      (by show ((sv (σOf errOps wD73.S0) 29).eval _).toNat = _
          rw [show sv (σOf errOps wD73.S0) 29 = .lit 1 by decide +kernel]; rfl) (by decide))
  · -- Below the last.
    have e : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 143)).eval (d73.envAt c.k g s.data) = true := hc.1
    rw [hprev, decide_eq_true_iff] at e
    exact kO _ s1 (to_errOps h hrs hA hb hm hpc (σs := σOf errOps wD73.S1) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (hbad (.inr e))
      (by show ((sv (σOf errOps wD73.S1) 29).eval _).toNat = _
          rw [show sv (σOf errOps wD73.S1) 29 = .lit 1 by decide +kernel]; rfl) (by decide))
  · -- On to record `i + 1`.
    have e1 : (SBool.cmp .eq .W64 (.var 142) (.bin .add .W64 (.lit 88) (.var 141))).not.eval
        (d73.envAt c.k g s.data) = true := hc.1
    have e2 : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 143)).eval (d73.envAt c.k g s.data) = false :=
      hc.2.1
    have e3 : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 35)).not.eval (d73.envAt c.k g s.data) = false :=
      hc.2.2.1
    rw [ev_not, hlast] at e1
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at e1
    rw [hprev, decide_eq_false_iff_not] at e2
    rw [ev_not, hult] at e3
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_iff] at e3
    have hσ : (List.range 120).all (fun k ↦ decide (sv σLL k = .var k)) = true := by decide +kernel
    have hsv : sv σLL 141 = .bin .add .W64 (.lit 88) (.var 141) ∧ sv σLL 142 = .var 142 ∧
        sv σLL 143 = .load 6 0 8 ∧
        sv σLL 147 = .bin .add .W64 (.var 103) (.bin .add .W64 (.lit 88) (.var 141)) := by
      decide +kernel
    have hok : ¬ (c.A.instructions.length ≤ c.A.hints[i].getD 0 0 ∨
        (some (pcOf (c.A.hints.getD (i - 1) []))).elim false (c.A.hints[i].getD 0 0 < ·)) := by
      simp only [Option.elim, decide_eq_true_eq, Nat.not_le, not_or]
      rw [← hpci]
      exact ⟨e3, e2⟩
    refine kL _ s1 (to_d73 h hrs rfl hA hJ0 hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hσ (i := i + 1)
      (lists := lists + if some (pcOf (c.A.hints.getD (i - 1) [])) = some (pcOf (c.A.hints.getD i []))
        then 0 else 1) (by omega) (by omega) (by split <;> omega) ?_
      (hcnt σLL (by decide +kernel)) ?_ ?_ ?_ ?_)
    · rw [hchk, hdrop, checkPcs_ok hok, Nat.add_sub_cancel, ← hpci]
    · show (sv σLL 141).eval _ = _
      rw [hsv.1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 88) (g 141) = _
      rw [h141, add_ofNat]
      congr 1
      omega
    · show (sv σLL 142).eval _ = _
      rw [hsv.2.1]
      exact h142
    · show (sv σLL 143).eval _ = _
      rw [hsv.2.2.1, Nat.add_sub_cancel]
      exact hload
    · show (sv σLL 147).eval _ = _
      rw [hsv.2.2.2]
      show BinOp.apply .add .W64 (g 103) (BinOp.apply .add .W64 (BitVec.ofNat 64 88) (g 141)) = _
      rw [g103 hg hne, h141, add_ofNat, add_ofNat]
      congr 1
      omega
  · -- Past the last record: to `e65`.
    have e1 : (SBool.cmp .eq .W64 (.var 142) (.bin .add .W64 (.lit 88) (.var 141))).not.eval
        (d73.envAt c.k g s.data) = false := hc.1
    have e2 : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 143)).eval (d73.envAt c.k g s.data) = false :=
      hc.2.1
    have e3 : (SBool.cmp .ult .W64 (.load 6 0 8) (.var 35)).not.eval (d73.envAt c.k g s.data) = false :=
      hc.2.2.1
    rw [ev_not, hlast] at e1
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_iff] at e1
    rw [hprev, decide_eq_false_iff_not] at e2
    rw [ev_not, hult] at e3
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_iff] at e3
    have hok : ¬ (c.A.instructions.length ≤ c.A.hints[i].getD 0 0 ∨
        (some (pcOf (c.A.hints.getD (i - 1) []))).elim false (c.A.hints[i].getD 0 0 < ·)) := by
      simp only [Option.elim, decide_eq_true_eq, Nat.not_le, not_or]
      rw [← hpci]
      exact ⟨e3, e2⟩
    have hnil : c.A.hints.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    refine kE _ s1 (to_e65 h hrs rfl hA hJ0 hm hpc (σs := σOf e65 wD73.S2) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (lists := lists + if some (pcOf (c.A.hints.getD (i - 1) [])) = some (pcOf (c.A.hints.getD i []))
        then 0 else 1) (by split <;> omega) ?_ (hcnt _ (by decide +kernel)))
    rw [hchk, hdrop, checkPcs_ok hok, hnil, checkPcs_nil, ← hpci]

/-- **The `pc`s' loop from record `i`**, `k` records left: to `errOps` or `e65`. -/
theorem loopD (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kO : ∀ g s, AtS c errOps (PErrOps c) g s → Eventually (step1 Host.exe) Q s)
    (kE : ∀ g s, AtS c e65 (PE65 c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ k i, c.A.hints.length - i = k → ∀ g s, AtS c d73 (PD73 c i) g s →
      Eventually (step1 Host.exe) Q s := by
  intro k
  induction k with
  | zero => exact fun i hk g s hA ↦ absurd hA.p.2.2.1 (by omega)
  | succ k ih =>
    exact fun i hk ↦ stepD73 h hp kO kE fun g s hA ↦ ih (i + 1) (by omega) g s hA

/-- **Phase D**: from `c63`, the `pc`s checked, to `e65`; a `pc` refused, to `errOps`. -/
theorem phaseD (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kO : ∀ g s, AtS c errOps (PErrOps c) g s → Eventually (step1 Host.exe) Q s)
    (kE : ∀ g s, AtS c e65 (PE65 c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c c63 (PC63 c) g s → Eventually (step1 Host.exe) Q s :=
  stepC63 h hp kE (stepD0 h hp kO kE (loopD h hp kO kE _ 1 rfl))

end

/-! ## The leaves' frame words, checked here (a walk's state reduces only in its own module) -/

theorem kG_w608 : ∀ t < 8, findWrite 0 (slot 608 + t) wKR.S0.mem = some (.label emptyGroupLabel, t) := by
  decide +kernel
theorem kG_w616 : ∀ t < 8, findWrite 0 (slot 616 + t) wKR.S0.mem = some (.lit 0, t) := by decide +kernel
theorem kG_w624 : ∀ t < 8, findWrite 0 (slot 624 + t) wKR.S0.mem = some (.lit 0, t) := by decide +kernel
theorem kG_w632 : ∀ t < 8, findWrite 0 (slot 632 + t) wKR.S0.mem = some (.lit 0, t) := by decide +kernel
theorem kG_pl : ∀ o < 16, findWrite 0 (slot 152 + o) wKR.S0.mem = none := by decide +kernel
theorem kG_sv : sv σKG 44 = .label emptyGroupLabel ∧ sv σKG 36 = .var 111 ∧ sv σKG 37 = .var 110 ∧
    sv σKG 38 = .var 113 ∧ sv σKG 39 = .var 112 ∧ sv σKG 40 = .var 115 ∧ sv σKG 41 = .var 114 ∧
    sv σKG 42 = .var 105 ∧ sv σKG 43 = .var 104 ∧ sv σKG 50 = .var 102 ∧ sv σKG 51 = .var 103 := by
  decide +kernel
theorem kG_low : (List.range 36).all (fun k ↦ decide (sv σKG k = .var k)) = true := by decide +kernel

section checks
example : edgeOk2 (σOf e65 wC63.S0) c63 e65 6 wC63.S0 dirty0 = true := by decide +kernel
example : edgeOk2 σC0 c63 d0 6 wC63.S1 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf errOps wD0.S0) d0 errOps 6 wD0.S0 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf e65 wD0.S1) d0 e65 6 wD0.S1 dirty0 = true := by decide +kernel
example : edgeOk2 σ0L d0 d73 6 wD0.S2 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf errOps wD73.S0) d73 errOps 6 wD73.S0 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf errOps wD73.S1) d73 errOps 6 wD73.S1 dirty0 = true := by decide +kernel
example : edgeOk2 σLL d73 d73 6 wD73.S2 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf e65 wD73.S2) d73 e65 6 wD73.S2 dirty0 = true := by decide +kernel
example : callOk2 [] [(.rax, 144), (.rdx, 145)] [] e65 kR 6 wE65.S0 dirty0 [] [] = true := by
  decide +kernel
example : edgeOk2 (σOf r67 wKR.S0) kR r67 6 wKR.S0 dirty0 = true := by decide +kernel
example : edgeOk2 σKG kR group 6 wKR.S0 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf errMap wRR.S0) rR errMap 6 wRR.S0 dirty0 = true := by decide +kernel
example : edgeOk2 σRG rR group 6 wRR.S0 dirty0 = true := by decide +kernel
end checks


section
variable [Host] {c : SC}

/-! ## The statics in memory that agrees on them -/

/-- **`StartStatics` in memory that agrees on the statics.** -/
theorem StartStatics.congr {σ : RtState} {d d' : DataMem} {stk : BitVec 64 × Nat}
    {objs : List (BitVec 64 × Nat)} (h : StartStatics σ d stk objs)
    (hag : AgreeOn d d' (staticsIn d)) : StartStatics σ d' stk objs := by
  obtain ⟨-, hc, hr, hown⟩ := h
  have hgb : Build.X64.gPowBlocks d' = Build.X64.gPowBlocks d :=
    gPowBlocks_congr fun i hi ↦ hag _ (List.mem_append_left _ tablesRegion_mem) i hi
  unfold StartStatics staticsIn
  rw [hgb]
  refine ⟨hc d' hag, fun d'' h'' ↦ hc d'' fun r hr' i hi ↦ (h'' r hr' i hi).trans (hag r hr' i hi),
    hr, fun r hr' ↦ ⟨fun i hi ↦ ?_, (hown r hr').2⟩⟩
  rw [hag r hr' i hi]
  exact (hown r hr').1 i hi

/-- The statics' regions in memory that agrees with the entry's on them. -/
theorem staticsIn_eq {d : DataMem} (hag : StKept c (staticsIn c.m0.dmem) d) :
    staticsIn d = staticsIn c.m0.dmem := by
  unfold staticsIn
  rw [gPowBlocks_congr fun i hi ↦ hag.1 _ (List.mem_append_left _ tablesRegion_mem) i hi]

/-- `KEYS`' `tls_index` is one of the statics. -/
theorem idx_static : (addrOf keysTlsIndexLabel, 16) ∈ staticsIn c.m0.dmem := by
  simp [staticsIn, staticRegions, startRo]

/-! ## `RandomState::new`'s precondition at a cut -/

/-- **`KeysPre` at a call from a cut past phase A** (RSP the frame's base), from the entry's. -/
theorem keysPre_at (h : SHyp c) {σ : RtState}
    {d : MachineData} (hn : RtNow c.rc σ d.dmem) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem)
    (hrsp : rspOf d = c.base) (hag : StKept c (staticsIn c.m0.dmem) d.dmem) :
    KeysPre c.SM c.tb σ d c.S := by
  obtain ⟨⟨hmi, hwi, hms, hnws⟩, hnwi, hsi, hkr, -, hks, hri, hkh⟩ := h.keys
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  have hlo : rspOf d - BitVec.ofNat 64 c.S = c.base - BitVec.ofNat 64 c.S := by rw [hrsp]
  -- The call's stack is in the entry's.
  have hin : ∀ p, scratchRet d c.S p → scratchRet c.m0 (c.S + fsz) p := fun p hp ↦
    (stack_scratch h).mp (inRange_mono (by unfold scratchRet at hp; rwa [hlo] at hp) (by omega))
  have hsc : ∀ p, scratch d c.S p → scratchRet c.m0 (c.S + fsz) p := fun p hp ↦
    hin p (inRange_mono hp (by omega))
  have hst := staticsIn_eq hag
  -- A static byte: as at the entry, none of the runtime's, off the call's stack, data memory.
  have hstat : ∀ r ∈ staticsIn d.dmem, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
      ¬ scratch d c.S (r.1 + BitVec.ofNat 64 i) ∧ (d.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome :=
    fun r hr i hi ↦ by
      rw [hst] at hr
      obtain ⟨hm, hf, hs, -, -⟩ := static_byte h hr hi
      exact ⟨fun ho ↦ hf (hn.2.2.2 _ ho), fun hx ↦ hs (hsc _ hx), hk.getRt (fun ho ↦ hf (.inl ho)) hm⟩
  -- `KEYS`' `tls_index` and its slot are data memory still.
  have hidx : ∀ i < 16, ¬ c.σ₀.own (addrOf keysTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi ho ↦
    (static_byte h idx_static hi).2.1 (.inl ho)
  have hkc : ∀ i < 24, ¬ c.σ₀.own (keysCell c.tb + BitVec.ofNat 64 i) := fun i hi ↦
    ((hkr (keysCell c.tb, 24) List.mem_cons_self).2.2.2 i hi).2.2
  refine ⟨⟨fun i hi ↦ hk.getRt (hidx i hi) (hmi i hi), ⟨fun i hi ↦ ?_, ?_⟩,
    fun i hi ↦ hk.getRt (hkc i hi) (hms i hi), hnws⟩, hnwi, fun i hi hx ↦ hsi i hi (hin _ hx), fun r hr ↦ ?_, ?_, fun p hp ↦ by rw [hst]; exact hks p hp,
    RandomInit.later hri hag.2.2.1 hag.2.2.2.1 (by
      have h16 := hri.2.2.2.2.2.2.2.1
      have hf : fsz = 976 := rfl
      rw [hrsp, hb]
      omega) fun p ⟨r, hr, hin'⟩ ↦ ?_, hkh⟩
  · have := hwi.1 i hi
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Repr.addr_add] at this ⊢
    exact hk.getRt (hidx _ (by omega)) this
  · rw [← hwi.2]
    refine ProverX64V3Clmul.Shim.wordOf_congr fun i hi ↦ ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Repr.addr_add]
    exact hag.1 _ idx_static _ (by omega)
  · obtain ⟨hm, hnw, hgot, hx⟩ := hkr r hr
    refine ⟨fun i hi ↦ hk.getRt (hx i hi).2.2 (hm i hi), hnw, hgot, fun i hi ↦ ⟨(hx i hi).1, fun hs ↦ (hx i hi).2.1 (hin _ hs),
      fun ho ↦ ?_⟩⟩
    exact Ctx.not_fresh (hm i hi) (hx i hi).2.2 (hn.2.2.2 _ ho)
  · intro σs stk objs hS d' hd'
    refine StartStatics.congr hS fun r hr i hi ↦ hd' _ fun hx ↦ ?_
    obtain ⟨ho, hs, hm⟩ := hstat r hr i hi
    rcases hx with hx | hx | hx | hx
    · exact hks _ hx (by rw [← hst]; exact ⟨r, hr, inRange_ofs _ hi⟩)
    · exact ho hx
    · exact hs hx
    · rw [Option.isNone_iff_eq_none.mp hx] at hm
      cases hm
  · -- The bytes `hashmap_random_keys` reads and writes: off the entry's stack, not fresh.
    have hb' : ¬ c.rc.Fresh p ∧ ¬ scratchRet c.m0 (c.S + fsz) p := by
      rcases List.mem_append.mp hr with hr | hr
      · have := keys_byte h ⟨r, List.mem_cons_of_mem _ hr, hin'⟩
        exact ⟨this.2.1, this.2.2.1⟩
      · exact (reads_byte h ⟨r, hr, hin'⟩).2
    exact ⟨fun hs ↦ hb'.2 (hin _ hs), fun ho ↦ hb'.1 (hn.2.2.2 _ ho)⟩


/-! ## A call that writes the statics memory -/

/-- **The return of one call that also writes the statics memory** (`G` fresh or `SM`) is at the next cut `B`. -/
theorem call_retSM (h : SHyp c) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A P g s)
    (hheld : ∀ r b n, 6 ≤ r → (A.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ i < n,
      c.Held (b + BitVec.ofNat 64 i))
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {l : Label}
    {i : Nat} (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call l i))
    {lim : List (Nat × Nat × Nat)}
    {todo : List HeapBlock} {σ : RtState} (hn : RtNow c.rc σ s1.data.dmem) (hth : SameThreads c.σ₀ σ)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem) (hrsp : rspOf s1.data = c.base)
    {Qc : MachineData → MachineData → Prop} (hi : B.i = i)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {G : BitVec 64 → Prop} (hG : ∀ a, G a → c.rc.Fresh a ∨ c.SM a)
    (hok : callOk2 σs res resM A B 6 S lim clim [] = true) (hB6 : B.rs.length ≤ 6)
    (hBal : B.aliases = []) (hBbd : B.bounds = [])
    (hcv : (A.dirty ++ lim ++ clim).all (covered σs (exOf res resM) A B) = true)
    (hQ : ∀ s2 : MachineState, Qc s1.data s2.data → ∃ (σ' : RtState) (W : BitVec 64 → Prop),
      RtPost c.rt c.S σ σ' W s1.data s2.data ∧
      (∀ a, W a → InLim (A.envAt c.k g s.data) clim a ∨ G a) ∧
      (∀ a, σ'.own a → σ.own a ∨ (s1.data.dmem.get? a).isNone) ∧
      (∀ b ∈ todo, b ∈ σ'.live ∧ ∀ j < b.2, ¬ W (b.1 + BitVec.ofNat 64 j)) ∧
      (RtNow c.rc σ' s2.data.dmem → SameThreads c.σ₀ σ' → (TodoOk c.rc σ todo s1.data.dmem s1.data.dmem →
          TodoOk c.rc σ' todo s1.data.dmem s2.data.dmem) → KeptRel (rtRel c.σ₀.own) c.m0.dmem s2.data.dmem →
        P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2.data)) :
    ∀ s2 : MachineState, s2.pc = retOf s1.data → rspOf s2.data = rspOf s1.data + 8#64 → Qc s1.data s2.data → AtS c B P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2 := by
  intro s2 hpc2 hsp2 hq0
  refine At2.call_result (Qc := Qc) hA hm hi (Rc := Rc c σ G s1.data) hok (hpc2.trans hpc.2) hsp2 hq0 fun s2 hq ↦ ?_
  obtain ⟨σ', W, hpost, hW, hown, hlive, hP'⟩ := hQ s2 hq
  have hk2 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s2.data.dmem := hk.trans_rt hpost.keep (fun _ h ↦ h) hn.2.2.2
  have hn2 : RtNow c.rc σ' s2.data.dmem := rtNow_post hpost hn.2.2.2 hk fun a ha _ hns hsome ↦ by
    rcases hown a ha with h' | h'
    · exact absurd h' hns
    · rw [Option.isNone_iff_eq_none.mp h'] at hsome
      cases hsome
  have hce : CallEff (A.envAt c.k g s.data) c.Out c.m0 B
      (gC σs res resM (A.envAt c.k g s.data) s2.data) 6 clim (Rc c σ G s1.data) s1.data s2.data
      (rtRel c.σ₀.own) :=
    callEff_rtSM h hrs hlab hA hpost hn.2.2.2 hk hrsp hW hG fun r b n h6 hr j hj hrc ↦ by
      have hh := hheld r b n h6 hr j hj
      rcases hrc with h' | h' | h' | h'
      · exact hh.not_fresh (hn.2.2.2 _ h')
      · exact hh.2.2.1 h'
      · rcases hG _ h' with hg | hg
        · exact hh.not_fresh hg
        · exact hh.2.2.2 hg
      · have := hk.getRt hh.2.1 hh.1
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
  refine ⟨hce, fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none hB6,
    (fun q hq ↦ by rw [hBal] at hq; cases hq), (fun q hq ↦ by rw [hBbd] at hq; cases hq),
    (fun a ha ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcv (ha.elim id False.elim))),
    hP' hn2 ⟨hpost.threads.1.trans hth.1, hpost.threads.2.trans hth.2⟩ (fun ht ↦ todo_post h hn ht (W := W) (hpost.2.2.2.1.mono fun a ha ↦ by
        rcases ha with ha | ha | ha | ha
        · exact .inl ha
        · refine .inr (.inl ?_)
          unfold scratch at ha
          rwa [hrsp] at ha
        · exact .inr (.inr (.inl ha))
        · exact .inr (.inr (.inr ha)))
      (fun b hb ↦ (hlive b hb).1) fun b hb j hj ↦ (hlive b hb).2 j hj) hk2⟩

/-- **`call_step` for one call that also writes the statics memory** (`G` fresh or `SM`) and may end at a stop in `E`. -/
theorem call_stepSM (h : SHyp c) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A P g s)
    (hheld : ∀ r b n, 6 ≤ r → (A.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ i < n,
      c.Held (b + BitVec.ofNat 64 i))
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {l : Label}
    {i : Nat} (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call l i))
    {lim : List (Nat × Nat × Nat)}
    {todo : List HeapBlock} {σ : RtState} (hn : RtNow c.rc σ s1.data.dmem) (hth : SameThreads c.σ₀ σ)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem) (hrsp : rspOf s1.data = c.base)
    {Qc : MachineData → MachineData → Prop} {E : MachineState → Prop}
    (hcall : Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s1.data ∧ rspOf st.data = rspOf s1.data + 8#64 ∧
      Qc s1.data st.data) ∨ E st) ⟨s1.data, Kraken.label! l⟩) (hi : B.i = i)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {G : BitVec 64 → Prop} (hG : ∀ a, G a → c.rc.Fresh a ∨ c.SM a)
    (hok : callOk2 σs res resM A B 6 S lim clim [] = true) (hB6 : B.rs.length ≤ 6)
    (hBal : B.aliases = []) (hBbd : B.bounds = [])
    (hcv : (A.dirty ++ lim ++ clim).all (covered σs (exOf res resM) A B) = true)
    (hQ : ∀ s2 : MachineState, Qc s1.data s2.data → ∃ (σ' : RtState) (W : BitVec 64 → Prop),
      RtPost c.rt c.S σ σ' W s1.data s2.data ∧
      (∀ a, W a → InLim (A.envAt c.k g s.data) clim a ∨ G a) ∧
      (∀ a, σ'.own a → σ.own a ∨ (s1.data.dmem.get? a).isNone) ∧
      (∀ b ∈ todo, b ∈ σ'.live ∧ ∀ j < b.2, ¬ W (b.1 + BitVec.ofNat 64 j)) ∧
      (RtNow c.rc σ' s2.data.dmem → SameThreads c.σ₀ σ' → (TodoOk c.rc σ todo s1.data.dmem s1.data.dmem →
          TodoOk c.rc σ' todo s1.data.dmem s2.data.dmem) → KeptRel (rtRel c.σ₀.own) c.m0.dmem s2.data.dmem →
        P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2.data)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c B P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2 ∨ E s2) s1 := by
  have hr := call_retSM h hrs hlab hA hheld hm hpc hn hth hk hrsp hi hG hok hB6 hBal hBbd hcv hQ
  have hs : s1 = ⟨s1.data, Kraken.label! l⟩ := by
    obtain ⟨_, _⟩ := s1
    exact congrArg _ hpc.1
  rw [hs]
  exact hcall.mono fun s2 h ↦ h.imp_left fun h ↦ hr s2 h.1 h.2.1 h.2.2


/-! ## What a call keeps -/

/-- **A byte a call keeps**: data memory at the entry, none of the runtime's then, not the
callees' stack, not written (`W`). -/
theorem keep_post {σ σ' : RtState} {W Gr : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hrp : RtPostGive c.rt c.S σ σ' W Gr d1 d2) (hn : RtNow c.rc σ d1.dmem) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem)
    (hrsp : rspOf d1 = c.base) {a : BitVec 64} (hm0 : (c.m0.dmem.get? a).isSome)
    (hno : ¬ c.σ₀.own a) (hnb : ¬ c.Below a) (hW : ¬ W a) :
    d2.dmem.get? a = d1.dmem.get? a := by
  refine hrp.2.2.2.1 a fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact Ctx.not_fresh hm0 hno (hn.2.2.2 _ hx)
  · unfold scratch at hx
    rw [hrsp] at hx
    exact hnb hx
  · exact hW hx
  · have := hk.getRt hno hm0
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this

/-- A frame byte is not the callees' stack. -/
theorem frame_not_below (h : SHyp c) {o : Nat} (ho : o < fsz + 8) :
    ¬ c.Below (c.base + BitVec.ofNat 64 o) := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  unfold SC.Below
  rw [inRange_iff (by omega), hl, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`PC63` across memory** that keeps the blocks, the input's bytes and the `Vec`'s pointer and
length words, `SBase` after, the ghosts below `120` kept. -/
theorem pc63_mem {g g' : Nat → BitVec 64} {d d' : MachineData} (hJ : PC63 c g d)
    (hb' : SBase c (nameOpBlocks g) d')
    (hblk : ∀ b ∈ nameOpBlocks g, ∀ i < b.2,
      d'.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.dmem.get? (b.1 + BitVec.ofNat 64 i))
    (hR : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d'.dmem.get? p = d.dmem.get? p)
    (hfr : ∀ o < 16, d'.dmem.get? (c.base + BitVec.ofNat 64 (slot 152 + o)) =
      d.dmem.get? (c.base + BitVec.ofNat 64 (slot 152 + o)))
    (he : ∀ k, k < 120 → g' k = g k) : PC63 c g' d' := by
  obtain ⟨prog, hmp, hmp', hlen, -, hN, hg, h33, hcap, hov, hpl⟩ := hJ
  have hN1 : NamesVec c d'.dmem g c.A.names := by
    refine hN.frame (fun i hi ↦ ?_) hR
    have hn0 : (g 30).toNat ≠ 0 := by rw [hN.2.1]; omega
    have := hblk (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat)
      (by simp [nameOpBlocks, vecBlock, hn0]) i (by simp only; rw [hN.2.1]; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hov1 : OpsVec d'.dmem g prog := hov.frame fun h0 i hi ↦
    (hblk (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat) (by simp [nameOpBlocks, vecBlock, h0]) i hi)
  have hpl1 : OpsPL c d'.dmem g := fun i hi ↦ by
    refine ⟨?_, ?_⟩
    · rw [hfr i (by omega)]
      exact (hpl i hi).1
    · rw [show slot 160 + i = slot 152 + (8 + i) by simp only [slot]; omega, hfr _ (by omega),
        show slot 152 + (8 + i) = slot 160 + i by simp only [slot]; omega]
      exact (hpl i hi).2
  exact ⟨prog, hmp, OpsJ.congr ⟨hmp', hlen, hb', hN1, hg, h33, hcap, hov1, hpl1⟩ he⟩

/-! ## `RandomState::new`'s keys -/

/-- **After `RandomState::new`'s keys** (`kR`): the `pc`s checked, the keys any two words. -/
abbrev PKR (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop := PE65 c g d

/-- **`e65`'s walk**: `RandomState::new`'s keys, used with its continuation from `kR`. -/
theorem stepE65_cont (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (hks : RandomStateCont Q c.rt c.S c.SM c.tb c.m0.dmem)
    (kK : ∀ g s, AtS c kR (PKR c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c e65 (PE65 c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : e65.rs.take 6 = baseRs := rfl
  obtain ⟨hJ, lists, hle, hchk, h140⟩ := hA.p
  have hJ0 := hJ
  obtain ⟨-, -, -, hb⟩ := prog_len hJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpl⟩ := hJ
  have hb0 : (e65.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (e65.envAt c.k g s.data) (withPL e65) s.data :=
    (hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1).withKnownBytes
      fun i hi ↦ by rw [hb0]; exact (hpl i hi).2
  refine walk_then hp wE65 hA.wf ⟨rfl, trivial⟩ hA.pc hm0 ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hw : writesWithin wE65.S0 dirty0 = true := by decide +kernel
  obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
  obtain ⟨hdf1, ⟨σ, hn, ht, hlv, hth⟩, hin1, hhole1, hag1⟩ := hb1
  have hrsp : rspOf s1.data = c.base := by
    have := leaf_ptr0 (A := e65) rfl hA.fixed hm (r := .rsp) (o := 0) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this
  have hkp := keysPre_at h hn hk1 hrsp hag1
  have hst := staticsIn_eq hag1
  have hs : s1 = ⟨s1.data, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ := by
    obtain ⟨_, _⟩ := s1
    exact congrArg _ hpc.1
  rw [hs]
  refine hks σ s1.data ⟨by call_rule hdf1, rtpre_of h hn hk1 hrsp, hkp⟩ hag1.2.2.2.1 fun s2 hpc2 hsp2 hq0 ↦ kK _ s2 (call_retSM h hrs rfl hA (fun r b n h6 hr ↦ absurd (regions_lt hr) (by
      show ¬ r < 6; omega)) hm hpc (todo := nameOpBlocks g) hn hth hk1 hrsp
    (Qc := KeysCallPost c.rt c.S c.SM c.tb σ) rfl (σs := []) (res := [(.rax, 144), (.rdx, 145)])
    (resM := []) (lim := dirty0) (clim := []) (G := fun a ↦ c.SM a ∧ InRegions (keysRegions c.tb) a)
    (fun _ ha ↦ .inr ha.1) (by decide +kernel) (by decide) rfl rfl (by decide +kernel)
    (fun s2 hq ↦ ?_) s2 hpc2 hsp2 hq0)
  obtain ⟨hdf2, σ', hrp, hng, hlive, hhole, hrs2, hkd2, -⟩ := hq
  -- A byte of `KEYS` or `getrandom`'s statics is not fresh.
  have hkf : ∀ a, InRegions (keysRegions c.tb) a → ¬ c.rc.Fresh a := fun a ha ↦ (keys_byte h ha).2.1
  refine ⟨σ', _, hrp, fun a ha ↦ .inr ha, hng, fun b hbm ↦ ⟨hlive ▸ (ht.2 b hbm).1,
    fun j hj hW ↦ hkf _ hW.2 ((ht.2 b hbm).2.1 j hj)⟩, fun hn2 hth2 htt hk2 ↦ ?_⟩
  have hkeep := fun {a} (hm0 : (c.m0.dmem.get? a).isSome) (hno : ¬ c.σ₀.own a) (hnb : ¬ c.Below a)
      (hW : ¬ (c.SM a ∧ InRegions (keysRegions c.tb) a)) ↦ keep_post hrp hn hk1 hrsp hm0 hno hnb hW
  have hR2 : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → s2.data.dmem.get? p = s1.data.dmem.get? p :=
    fun p hp hm0 ↦ hkeep hm0 (h.areas p hp).1
      (fun hB ↦ (h.areas p hp).2.1 ((stack_scratch h).mp (below_stack h hB)))
      fun hW ↦ (h.sm p hW.1).2.2.2.2.1 hp
  have hagS : AgreeOn c.m0.dmem s2.data.dmem (staticsIn c.m0.dmem) := fun r hr i hi ↦ by
    obtain ⟨hm, hf, hs, -, -⟩ := static_byte h hr hi
    rw [hkeep hm (fun ho ↦ hf (.inl ho)) (fun hB ↦ hs ((stack_scratch h).mp (below_stack h hB)))
      fun hW ↦ hkp.2.2.2.2.2.1 _ hW.2 (by rw [hst]; exact ⟨r, hr, inRange_ofs _ hi⟩)]
    exact hag1.1 r hr i hi
  -- The random statics: their values and the state byte from the callee, what it only reads kept.
  have hhk2 : HrkKept c s2.data.dmem := by
    refine ⟨fun r hr i hi ↦ ?_, hrs2, fun r hr i hi ↦ ?_, fun h0 ↦ ?_⟩
    · have := keys_byte h ⟨r, hr, inRange_ofs _ hi⟩
      exact hk2.getRt (fun ho ↦ this.2.1 (.inl ho)) this.1
    · have ha : InRegions hrkReads (r.1 + BitVec.ofNat 64 i) := ⟨r, hr, inRange_ofs _ hi⟩
      obtain ⟨hm, hf, hs⟩ := reads_byte h ha
      rw [hkeep hm (fun ho ↦ hf (.inl ho)) (fun hB ↦ hs ((stack_scratch h).mp (below_stack h hB)))
        fun hW ↦ (h.reads _ ha).1 hW.1]
      exact hag1.2.2.2.1 r hr i hi
    · obtain ⟨h1, h2⟩ := hag1.2.2.2.2 h0
      obtain ⟨h3, h4⟩ := hkd2 h1
      exact ⟨h3, fun r hr i hi ↦ (h4 r hr i hi).trans (h2 r hr i hi)⟩
  have htt' := htt (TodoOk.self ht)
  have hb2 : SBase c (nameOpBlocks g) s2.data :=
    ⟨hdf2, ⟨σ', hn2, TodoOk.self htt', by rw [LiveFrom, hlive]; exact hlv, hth2⟩,
      fun p hp hm0 ↦ (hR2 p hp hm0).trans (hin1 p hp hm0), hhole1.trans hhole, hagS, hhk2⟩
  have hgk : ∀ k, k < 144 → gC [] [(.rax, 144), (.rdx, 145)] [] (e65.envAt c.k g s.data) s2.data k = g k :=
    fun k hk ↦ by rw [gCsv (by simp; omega) rfl]; rfl
  have hfw : ∀ o < 16, findWrite 0 (slot 152 + o) wE65.S0.mem = none := by decide +kernel
  refine ⟨pc63_mem hJ0 hb2
      (fun b hbm i hi ↦ ((htt'.2 b hbm).2.2.1 i hi).trans
        (todo_same h hrs hA hb (by decide +kernel) hsame hbm hi))
      (fun p hp hm0 ↦ (hR2 p hp hm0).trans (hin1 p hp hm0 |>.trans (hb.2.2.1 p hp hm0).symm))
      (fun o ho ↦ by
        rw [hkeep (held_frame h (by simp only [slot, fsz]; omega)).1
          (held_frame h (by simp only [slot, fsz]; omega)).2.1
          (frame_not_below h (by simp only [slot, fsz]; omega))
          fun hW ↦ (h.sm _ hW.1).2.1 (frame_scratch h (inRange_ofs _ (by simp only [slot, fsz]; omega)))]
        exact leaf_frame rfl hA hm (by simp only [slot, fsz]; omega) (hfw o ho))
      fun k hk ↦ hgk k (by omega), lists, hle, hchk, by rw [hgk 140 (by omega)]; exact h140⟩

/-- **`e65`'s walk**: `RandomState::new`'s keys, its return at `kR`, or its stop in `E`. -/
theorem stepE65Or (h : SHyp c) (hp : Placed code c.k) {E : MachineState → Prop}
    (hks : RandomStateFrom E c.rt c.S c.SM c.tb c.m0.dmem) {Q : MachineState → Prop} (kE : ∀ s, E s → Q s)
    (kK : ∀ g s, AtS c kR (PKR c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c e65 (PE65 c) g s → Eventually (step1 Host.exe) Q s :=
  stepE65_cont h hp (hks.cont kE) kK

/-! ## Phase C's loop -/

/-- **The instructions' loop from record `j`**, `k` records left: to `errOps` or `c63`. -/
theorem loopC (h : SHyp c) (hp : Placed code c.k)
    (hdo : ∃ kd, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code kd ∧
      Kraken.label! "_RNvCs4d0hOShpCcT_17leanvm_prover_pin9decode_op" = Host.addrOf kd)
    (hS : 88 ≤ c.S) {Q : MachineState → Prop}
    (kO : ∀ g s, AtS c errOps (PErrOps c) g s → Eventually (step1 Host.exe) Q s)
    (kC : ∀ g s, AtS c c63 (PC63 c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ k j, c.A.instructions.length - j = k → ∀ ps g s, AtS c l59 (PL59 c j ps) g s →
      Eventually (step1 Host.exe) Q s := by
  intro k
  induction k with
  | zero => exact fun j hk ps g s hA ↦ absurd hA.p.1 (by omega)
  | succ k ih =>
    exact fun j hk ps ↦ stepL59 h hp hdo hS (stepDR h hp kO (stepX80 h hp kC
      fun ps' g s hA ↦ ih (j + 1) (by omega) ps' g s hA))

/-- **Phase C**: from `c56`, the instructions decoded, to `c63`; `vec_with`'s failure to
`errNames`, a record's to `errOps`. -/
theorem phaseC (h : SHyp c) (hp : Placed code c.k)
    (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.opSym 8 48 c.rt c.S)
    (hdo : ∃ kd, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code kd ∧
      Kraken.label! "_RNvCs4d0hOShpCcT_17leanvm_prover_pin9decode_op" = Host.addrOf kd)
    (hS : 88 ≤ c.S) {Q : MachineState → Prop}
    (kN : ∀ g s, AtS c errNames (PErrNames c) g s → Eventually (step1 Host.exe) Q s)
    (kO : ∀ g s, AtS c errOps (PErrOps c) g s → Eventually (step1 Host.exe) Q s)
    (kC : ∀ g s, AtS c c63 (PC63 c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c c56 (PC56 c) g s → Eventually (step1 Host.exe) Q s :=
  stepC56 h hp hvw (stepVR h hp kN kC (loopC h hp hdo hS kO kC _ 0 rfl []))


/-! ## The empty map -/

/-- **The empty table** `HashMap::new` makes: one bucket, `EMPTY`, nothing to grow into. -/
def emptyRT : ProverAsm.Runtime.HashTable.RawTable UInt32 VecWords :=
  ⟨0, 0, 0, fun _ ↦ ProverAsm.Runtime.HashTable.ctrlEmpty, fun _ ↦ 0, fun _ ↦ (0, 0, 0)⟩

theorem emptyRT_full {i : Nat} : ¬ emptyRT.Full i := by
  show ¬ (ProverAsm.Runtime.HashTable.ctrlEmpty.toNat < 0x80)
  decide

/-- The empty table holds the empty map. -/
theorem emptyRT_rep (hash : UInt32 → Nat) : emptyRT.Rep hash (fun _ ↦ none) where
  pow2 := ⟨0, rfl⟩
  small := .inl rfl
  empty := fun _ ↦ ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  ctrlOk := fun _ _ ↦ .inl rfl
  mirror := fun j _ ↦ by
    unfold ProverAsm.Runtime.HashTable.RawTable.trail
    split
    · rfl
    · split <;> rfl
  full := fun _ _ hf ↦ absurd hf emptyRT_full
  h2Ok := fun _ _ hf ↦ absurd hf emptyRT_full
  uniq := fun _ _ _ _ hf ↦ absurd hf emptyRT_full
  reach := fun _ _ h ↦ by cases h
  items := by decide
  growth := by decide

/-- A frame word a leaf wrote: the word of its value. -/
theorem leaf_word {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {X : Nat}
    (hX : slot X + 8 ≤ fsz + 8) {v : Sym} (hfw : ∀ t < 8, findWrite 0 (slot X + t) S.mem = some (v, t)) :
    WordAt s1.data.dmem (c.base + BitVec.ofNat 64 (slot X)) 8 (v.eval (A.envAt c.k g s.data)).toNat :=
  LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    rw [Repr.addr_add, hm.mem 0 c.base (fsz + 8) (base0 hA0 hA.fixed s.data _) _ (by omega)]
    unfold memByte
    rw [hfw i hi]

/-- The areas' words from phase A's ghosts. -/
theorem areasW_of (h : SHyp c) {g g' : Nat → BitVec 64} (hg : GA c 8 8 g)
    (he : g' 36 = g 111 ∧ g' 37 = g 110 ∧ g' 38 = g 113 ∧ g' 39 = g 112 ∧ g' 40 = g 115 ∧
      g' 41 = g 114 ∧ g' 42 = g 105 ∧ g' 43 = g 104 ∧ g' 50 = g 102 ∧ g' 51 = g 103) :
    AreasW c g' := by
  have hc : ∀ j < 8, (BitVec.ofNat 64 (c.cnt j)).toNat = c.cnt j := fun j hj ↦
    toNat_ofNat_lt (hdr_lt h (i := 2 * j + 1) (by omega))
  have hp : ∀ j < 8, (BitVec.ofNat 64 (c.aptr j)).toNat = c.aptr j := fun j hj ↦ by
    have := hdr_lt h (i := 2 * j) (by omega)
    apply toNat_ofNat_lt
    unfold SC.aptr areaPtr SC.ptr
    split
    · split <;> omega
    · exact this
  obtain ⟨e36, e37, e38, e39, e40, e41, e42, e43, e50, e51⟩ := he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e36, show g 111 = g (101 + 2 * 5) from rfl, hg.2 5 (by decide), hp 5 (by decide)]; rfl
  · rw [e37, show g 110 = g (100 + 2 * 5) from rfl, hg.1 5 (by decide), hc 5 (by decide)]; rfl
  · rw [e38, show g 113 = g (101 + 2 * 6) from rfl, hg.2 6 (by decide), hp 6 (by decide)]; rfl
  · rw [e39, show g 112 = g (100 + 2 * 6) from rfl, hg.1 6 (by decide), hc 6 (by decide)]; rfl
  · rw [e40, show g 115 = g (101 + 2 * 7) from rfl, hg.2 7 (by decide), hp 7 (by decide)]; rfl
  · rw [e41, show g 114 = g (100 + 2 * 7) from rfl, hg.1 7 (by decide), hc 7 (by decide)]; rfl
  · rw [e42, show g 105 = g (101 + 2 * 2) from rfl, hg.2 2 (by decide), hp 2 (by decide)]; rfl
  · rw [e43, show g 104 = g (100 + 2 * 2) from rfl, hg.1 2 (by decide), hc 2 (by decide)]; rfl
  · rw [e50, show g 102 = g (100 + 2 * 1) from rfl, hg.1 1 (by decide), hc 1 (by decide)]; rfl
  · rw [e51, show g 103 = g (101 + 2 * 1) from rfl, hg.2 1 (by decide), hp 1 (by decide)]; rfl

/-- The empty table and its group in memory that agrees with the entry's on the statics. -/
theorem emptyTable_at (h : SHyp c) {d : DataMem} (hag : StKept c (staticsIn c.m0.dmem) d) :
    EmptyTableAt d :=
  StaticsContent.emptyTable (h.statics.2.1 d hag.1)


/-! ## From `kR`: no list to `group`, else to `r67` -/

/-- **The map to reserve** (`r67`): the `pc`s checked, some list. -/
def PR67 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PE65 c g d ∧ g 140 ≠ 0#64

/-- **Into `group` from `kR`** with no list: the empty map. -/
theorem kR_group (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c kR (PKR c) g s)
    {s1 : MachineState} (hm : Match (kR.envAt c.k g s.data) wKR.S0 s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + group.i)) (h0 : g 140 = 0#64) :
    AtS c group (PGroup c) (gOf σKG (kR.envAt c.k g s.data)) s1 := by
  obtain ⟨hJ, lists, hle, hchk, h140⟩ := hA.p
  have hJ0 := hJ
  obtain ⟨prog, hmp, hplen, hb⟩ := prog_len hJ
  obtain ⟨-, -, -, -, -, -, hg, -, -, -, -⟩ := hJ
  have hlt := hints_lt h
  have hl0 : lists = 0 := by
    rw [h140] at h0
    exact (ofNat_eq0_iff (by omega)).mp h0
  subst hl0
  have hchk' : checkPcs prog.length c.ct.hints none 0 = pure 0 := by rw [hplen]; exact hchk
  obtain ⟨e44, e36, e37, e38, e39, e40, e41, e42, e43, e50, e51⟩ := kG_sv
  have hσ := kG_low
  refine edge_step (A := kR) (B := group) h rfl hA hb hm hpc (σs := σKG) (p := 6) (lim := dirty0)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    fun hb1 hsame ↦ ?_
  have hJ1 := pc63_leaf h rfl rfl hA hJ0 hm (by decide +kernel) kG_pl hsame hb1 (g' := g) fun _ _ ↦ rfl
  obtain ⟨prog', hmp', -, hlen', -, hN', -, -, -, hov', -⟩ := hJ1
  obtain rfl : prog = prog' := by rw [hmp] at hmp'; exact Except.ok.inj hmp'
  have hgl : ∀ k, k < 36 → gOf σKG (kR.envAt c.k g s.data) k = g k := fun k hk ↦ gOf_range hσ hk
  have hnb : nameOpBlocks (gOf σKG (kR.envAt c.k g s.data)) = nameOpBlocks g := by
    unfold nameOpBlocks
    rw [hgl 30 (by omega), hgl 31 (by omega), hgl 33 (by omega), hgl 34 (by omega)]
  have h44 : gOf σKG (kR.envAt c.k g s.data) 44 = (Kraken.label! emptyGroupLabel).toBitVec := by
    show (sv σKG 44).eval _ = _
    rw [e44]
    rfl
  have hag1 := hb1.2.2.2.2
  have het := emptyTable_at h hag1
  have hw : ∀ (X : Nat) (v : Sym), slot X + 8 ≤ fsz + 8 →
      (∀ t < 8, findWrite 0 (slot X + t) wKR.S0.mem = some (v, t)) →
      WordAt s1.data.dmem (c.base + BitVec.ofNat 64 (slot X)) 8 (v.eval (kR.envAt c.k g s.data)).toNat :=
    fun X v hX hfw ↦ leaf_word rfl hA hm hX hfw
  have hma : ∀ o, c.mapA + BitVec.ofNat 64 o = c.base + BitVec.ofNat 64 (slot (608 + o)) := fun o ↦ by
    unfold SC.mapA
    rw [Repr.addr_add, show slot 608 + o = slot (608 + o) by simp only [slot]; omega]
  refine ⟨[true, true, true], c.A.names, prog, 0, emptyRT, leads_group' h hmp hchk',
    by rw [hchk']; rfl, by rw [hplen]; exact instrs_lt h, ?_, ?_, ?_, ?_, emptyRT_rep _,
    fun _ ↦ h44, Nat.zero_le _, ?_⟩
  · rw [hnb, show ProverAsm.Runtime.HashTable.block 32 _ emptyRT.mask = [] from rfl, List.append_nil]
    exact hb1
  · exact hN'.congr fun k h1 h2 ↦ hgl k (by omega)
  · unfold OpsVec at hov' ⊢
    rw [hgl 33 (by omega), hgl 34 (by omega), hgl 35 (by omega)]
    exact hov'
  · rw [h44]
    refine ⟨?_, ?_, ?_, ?_, het.2.2.2, fun j hj ↦ ?_, fun i _ hf ↦ absurd hf emptyRT_full⟩
    · have := hw 608 (.label emptyGroupLabel) (by decide) kG_w608
      exact this
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hma]
      exact hw 616 (.lit 0) (by decide) kG_w616
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hma]
      exact hw 624 (.lit 0) (by decide) kG_w624
    · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, hma]
      exact hw 632 (.lit 0) (by decide) kG_w632
    · have := het.2.2.1 j (by simpa [ProverAsm.Runtime.HashTable.ctrlLen, emptyRT] using hj)
      rw [this, List.getElem_replicate]
      rfl
  · refine areasW_of h hg ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (show (sv σKG 36).eval _ = _; rw [e36]; rfl)
      | (show (sv σKG 37).eval _ = _; rw [e37]; rfl)
      | (show (sv σKG 38).eval _ = _; rw [e38]; rfl)
      | (show (sv σKG 39).eval _ = _; rw [e39]; rfl)
      | (show (sv σKG 40).eval _ = _; rw [e40]; rfl)
      | (show (sv σKG 41).eval _ = _; rw [e41]; rfl)
      | (show (sv σKG 42).eval _ = _; rw [e42]; rfl)
      | (show (sv σKG 43).eval _ = _; rw [e43]; rfl)
      | (show (sv σKG 50).eval _ = _; rw [e50]; rfl)
      | (show (sv σKG 51).eval _ = _; rw [e51]; rfl)

/-- **`kR`'s walk**: no list to `group` (the empty map), else to `r67`. -/
theorem stepKR (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kG : ∀ g s, AtS c group (PGroup c) g s → Eventually (step1 Host.exe) Q s)
    (kM : ∀ g s, AtS c r67 (PR67 c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c kR (PKR c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hJ := hA.p.1
  obtain ⟨-, -, -, hb⟩ := prog_len hJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpl⟩ := hJ
  have hb0 : (kR.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (kR.envAt c.k g s.data) (withPL kR) s.data :=
    (hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1).withKnownBytes
      fun i hi ↦ by rw [hb0]; exact (hpl i hi).2
  have e0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 140) (.var 140)) (.lit 0)).eval
      (kR.envAt c.k g s.data) = decide (g 140 = 0#64) := ev_eq0 _ _
  refine walk_then hp wKR hA.wf ⟨trivial, trivial, trivial⟩ hA.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Some list: to `r67`.
    have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 140) (.var 140)) (.lit 0)).not.eval
        (kR.envAt c.k g s.data) = true := hc.1
    rw [ev_not, e0] at e
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at e
    have hσ : (List.range 144).all (fun k ↦ decide (sv (σOf r67 wKR.S0) k = .var k)) = true := by
      decide +kernel
    refine kM _ s1 (edge_step (A := kR) (B := r67) h rfl hA hb hm hpc (σs := σOf r67 wKR.S0) (p := 6)
      (lim := dirty0) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) fun hb1 hsame ↦ ?_)
    obtain ⟨hJ', lists, hle, hchk, h140⟩ := hA.p
    refine ⟨⟨pc63_leaf h rfl rfl hA hJ' hm (by decide +kernel) (by decide +kernel) hsame hb1
      fun k hk ↦ gOf_range hσ (by omega), lists, hle, hchk, by rw [gOf_range hσ (by omega)]; exact h140⟩,
      by rw [gOf_range hσ (by omega)]; exact e⟩
  · -- No list: to `group`.
    have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 140) (.var 140)) (.lit 0)).not.eval
        (kR.envAt c.k g s.data) = false := hc.1
    rw [ev_not, e0] at e
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_iff] at e
    exact kG _ s1 (kR_group h hA hm hpc e)

end

/-! ## From `r67`: `reserve_rehash` for the lists, to `rR`; from `rR` to `errMap` or `group` -/

/-- **After `reserve_rehash`** (`rR`): every instruction decoded, the `pc`s checked with `lists`
lists counted; RAX all ones and the hint map at `608(%rsp)` a table holding the empty map with room
for `lists` entries, its block `start`'s; or another RAX and the map's mask (ghost `45`) still `0`.
-/
def PRR [Host] (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC63 c g d ∧ ∃ lists, checkPcs c.A.instructions.length c.A.hints none 0 = pure lists ∧
    ((g 146 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ ∃ t : HashTable.RawTable UInt32 VecWords,
        SBase c (nameOpBlocks g ++ HashTable.block 32 (g 44) t.mask) d ∧
        HashTable.RawTableAtBy 32 hintE d.dmem c.mapA (g 44) t ∧
        t.Rep (c.H (g 48) (g 49)) (fun _ ↦ none) ∧ t.mask ≠ 0 ∧ lists ≤ t.growth) ∨
      (g 146 ≠ BitVec.ofNat 64 (2 ^ 64 - 1) ∧ g 45 = 0#64 ∧ Host.refuses))

/-- A table holding the empty map has no full bucket. -/
theorem rep_none_full {H : UInt32 → Nat} {t : HashTable.RawTable UInt32 VecWords}
    (hr : t.Rep H (fun _ ↦ none)) {i : Nat} (hi : i ≤ t.mask) : ¬ t.Full i := fun hf ↦ by
  have := hr.full i hi hf
  simp at this

/-- **A table holding the empty map holds it under any hash**: no bucket is full. -/
theorem rep_none {H H' : UInt32 → Nat} {t : HashTable.RawTable UInt32 VecWords}
    (hr : t.Rep H (fun _ ↦ none)) : t.Rep H' (fun _ ↦ none) where
  pow2 := hr.pow2
  small := hr.small
  empty := hr.empty
  ctrlOk := hr.ctrlOk
  mirror := hr.mirror
  full := hr.full
  h2Ok := fun _ hi hf ↦ absurd hf (rep_none_full hr hi)
  uniq := hr.uniq
  reach := fun _ _ hk ↦ by cases hk
  items := hr.items
  growth := hr.growth

/-- **A table holding the empty map** in memory that keeps its header and its control bytes. -/
theorem rawTable_keep {H : UInt32 → Nat} {d d' : DataMem} {a ctrl : BitVec 64}
    {t : HashTable.RawTable UInt32 VecWords} (h : HashTable.RawTableAtBy 32 hintE d a ctrl t)
    (hr : t.Rep H (fun _ ↦ none))
    (ha : ∀ i < 32, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hc : ∀ j < HashTable.ctrlLen t.mask,
      d'.get? (ctrl + BitVec.ofNat 64 j) = d.get? (ctrl + BitVec.ofNat 64 j)) :
    HashTable.RawTableAtBy 32 hintE d' a ctrl t := by
  have hw : ∀ o, o + 8 ≤ 32 → ∀ i < 8, d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    rw [Repr.addr_add]
    exact ha _ (by omega)
  exact ⟨h.ptr.of_agree fun i hi ↦ ha i (by omega), h.mask.of_agree (hw 8 (by omega)),
    h.growth.of_agree (hw 16 (by omega)), h.items.of_agree (hw 24 (by omega)), h.align,
    fun j hj ↦ (hc j hj).trans (h.ctrlBytes j hj), fun i hi hf ↦ absurd hf (rep_none_full hr hi)⟩

/-- **The empty table** at `a`: its four words, the static group. -/
theorem emptyRT_at [Host] {d : DataMem} (het : EmptyTableAt d) {a : BitVec 64}
    (h0 : WordAt d a 8 (Kraken.label! emptyGroupLabel).toBitVec.toNat)
    (h1 : WordAt d (a + 8#64) 8 0) (h2 : WordAt d (a + 16#64) 8 0) (h3 : WordAt d (a + 24#64) 8 0) :
    HashTable.RawTableAtBy 32 hintE d a (Kraken.label! emptyGroupLabel).toBitVec emptyRT := by
  refine ⟨h0, h1, h2, h3, het.2.2.2, fun j hj ↦ ?_, fun _ _ hf ↦ absurd hf emptyRT_full⟩
  have := het.2.2.1 j (by simpa [ProverAsm.Runtime.HashTable.ctrlLen, emptyRT] using hj)
  rw [this, List.getElem_replicate]
  rfl

/-- The word whose 8 bytes hold `x`. -/
theorem word_of_wordAt8 {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) : word d a = x :=
  ProverAsm.Runtime.X64.FinishGrow.word_of_bytes fun i hi ↦ by
    rw [h.byte hi, LibcWitness.byteOf_eq]

/-- Two nonempty ranges, neither wrapping, apart: no byte of the one has what each byte of the other
has. -/
theorem apart_by {x y : BitVec 64} {n n' : Nat} (hx : NoWrap x n) (hy : NoWrap y n') (hn : 0 < n)
    (hn' : 0 < n') {P Q : BitVec 64 → Prop} (hP : ∀ p, InRange x n p → P p)
    (hQ : ∀ p, InRange y n' p → Q p) (hPQ : ∀ p, P p → Q p → False) : Apart x n y n' :=
  Classical.byContradiction fun hc ↦ by
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn' hc
    exact hPQ a (hP a ((inRange_iff hx).mpr ⟨h1, h2⟩)) (hQ a ((inRange_iff hy).mpr ⟨h3, h4⟩))

theorem gOf_var [Host] {σ : List (Nat × Sym)} {env : Env} {k : Nat} (h : sv σ k = .var k) :
    gOf σ env k = env.vars k := by
  show (sv σ k).eval env = _
  rw [h]
  rfl

section
variable [Host] {c : SC}

/-- `SBase` with fewer blocks. -/
theorem SBase.left {todo new : List HeapBlock} {d : MachineData} (hb : SBase c (todo ++ new) d) :
    SBase c todo d := by
  obtain ⟨hdf, ⟨σ, hn, ht, hlv⟩, hin, hhole, hag⟩ := hb
  exact ⟨hdf, ⟨σ, hn, ht.sub (List.nodup_append.mp ht.1).1 fun b hb ↦ List.mem_append_left _ hb,
    hlv⟩, hin, hhole, hag⟩

/-- `PC63` under ghosts that agree on the names', the instructions' and phase A's (`GA`). -/
theorem PC63.congr' {g g' : Nat → BitVec 64} {d : MachineData} (hJ : PC63 c g d)
    (he : ∀ k, (k < 36 ∨ (100 ≤ k ∧ k < 116)) → g' k = g k) : PC63 c g' d := by
  obtain ⟨prog, hmp, h1, h2, hb, hN, hg, h33, hcap, hov, hpl⟩ := hJ
  have hnb : nameOpBlocks g' = nameOpBlocks g := by
    unfold nameOpBlocks
    rw [he 30 (by omega), he 31 (by omega), he 33 (by omega), he 34 (by omega)]
  refine ⟨prog, hmp, h1, h2, by rw [hnb]; exact hb, hN.congr fun k h1 h2 ↦ he k (by omega),
    ⟨fun i hi ↦ by rw [he _ (by omega)]; exact hg.1 i hi, fun i hi ↦ by rw [he _ (by omega)]; exact hg.2 i hi⟩,
    by rw [he 33 (by omega)]; exact h33, hcap, ?_, ?_⟩
  · unfold OpsVec at hov ⊢
    rwa [he 33 (by omega), he 34 (by omega), he 35 (by omega)]
  · unfold OpsPL at hpl ⊢
    rwa [he 34 (by omega), he 35 (by omega)]

/-- **A word of a cut past phase A that the leaf does not write**: at the leaf as the cut says. -/
theorem cut_word {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {X : Nat}
    {v : Sym} (hX : slot X + 8 ≤ fsz + 8) (hw : (⟨0, slot X, 8, v⟩ : Write) ∈ A.words)
    (hf : ∀ t < 8, findWrite 0 (slot X + t) S.mem = none) :
    WordAt s1.data.dmem (c.base + BitVec.ofNat 64 (slot X)) 8 (v.eval (A.envAt c.k g s.data)).toNat :=
  LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    have hb : (A.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
    have hk := hA.m.known _ hw i hi
    dsimp only at hk
    rw [hb] at hk
    rw [Repr.addr_add, leaf_frame hA0 hA hm (by omega) (hf i hi)]
    exact hk

end

/-! ### The leaves' facts, checked here (a walk's state reduces only in its own module) -/

theorem r67_low : ∀ k < 144, k < 44 ∨ 49 < k → sv σ67R k = .var k := by decide +kernel
theorem r67_pl : ∀ o < 16, findWrite 0 (slot 152 + o) wR67.S0.mem = none := by decide +kernel
theorem rR_pl : ∀ o < 16, findWrite 0 (slot 152 + o) wRR.S0.mem = none := by decide +kernel
theorem rR_map : ∀ o < 32, findWrite 0 (slot 608 + o) wRR.S0.mem = none := by decide +kernel
theorem rM_sv : sv (σOf errMap wRR.S0) 29 = .lit 4 ∧ sv (σOf errMap wRR.S0) 30 = .var 30 ∧
    sv (σOf errMap wRR.S0) 31 = .var 31 ∧ sv (σOf errMap wRR.S0) 33 = .var 33 ∧
    sv (σOf errMap wRR.S0) 34 = .var 34 := by
  decide +kernel
theorem rG_sv : sv σRG 44 = .var 44 ∧ sv σRG 36 = .var 111 ∧ sv σRG 37 = .var 110 ∧
    sv σRG 38 = .var 113 ∧ sv σRG 39 = .var 112 ∧ sv σRG 40 = .var 115 ∧ sv σRG 41 = .var 114 ∧
    sv σRG 42 = .var 105 ∧ sv σRG 43 = .var 104 ∧ sv σRG 50 = .var 102 ∧ sv σRG 51 = .var 103 := by
  decide +kernel
theorem rG_low : (List.range 36).all (fun k ↦ decide (sv σRG k = .var k)) = true := by decide +kernel

section
variable [Host] {c : SC}

/-- The static group of the empty table is one of the statics. -/
theorem group_static : ((Kraken.label! emptyGroupLabel).toBitVec, 16) ∈ staticsIn c.m0.dmem := by
  simp [staticsIn, staticRegions, startRo]

/-- `reserve_rehash`'s pool is one of the statics. -/
theorem pool_static : ((Kraken.label! ".LCPI5_0").toBitVec, 16) ∈ staticsIn c.m0.dmem := by
  simp [staticsIn, staticRegions, startRo, HashTable.poolRegions, rehashPools]

/-- A byte of the statics: not the entry's stack, not fresh. -/
theorem static_in (h : SHyp c) {r : BitVec 64 × Nat} (hr : r ∈ staticsIn c.m0.dmem) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ scratchRet c.m0 (c.S + fsz) p ∧ ¬ c.rc.Fresh p := by
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (h.statics.2.2.1 r hr).1 hp
  exact ⟨(static_byte h hr hi).2.2.1, (static_byte h hr hi).2.1⟩

/-- A byte of the frame's `32` bytes from `616` is the entry's stack. -/
theorem map_scratch (h : SHyp c) {p : BitVec 64} (hp : InRange (c.base + BitVec.ofNat 64 616) 32 p) :
    scratchRet c.m0 (c.S + fsz) p :=
  frame_scratch h (inFrameOf h (o := 616) (n := 32) (by decide) (by decide) hp)

/-- **What `reserve_rehash` reads at the call from `r67`, pairwise apart**: the table's header (the
frame's `32` bytes from `616`), the call's stack, the static group and the pool (statics). -/
theorem r67_disj (h : SHyp c) {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base)
    (het : BytesAt d.dmem (Kraken.label! emptyGroupLabel).toBitVec (List.replicate 16 0xFF))
    (hpool : BytesAt d.dmem (Kraken.label! ".LCPI5_0").toBitVec (List.replicate 16 0x80)) :
    ProverAsm.Statement.TranscriptTier.Disjoint [(c.base + BitVec.ofNat 64 616, 32),
      ProverAsm.Statement.TranscriptTier.stackRegion d c.S,
      ((Kraken.label! emptyGroupLabel).toBitVec, 16), ((Kraken.label! ".LCPI5_0").toBitVec, 16)] ∧
    ProverAsm.Statement.TranscriptTier.NotOwned σ
      ((c.base + BitVec.ofNat 64 616, 32) :: HashTable.poolRegions rehashPools) := by
  have := h.rsp
  have hlt := low_toNat h
  have hgr := group_static (c := c)
  have hpr := pool_static (c := c)
  have hlo : rspOf d - BitVec.ofNat 64 c.S = c.base - BitVec.ofNat 64 c.S := by rw [hrsp]
  have hstk : ∀ p, InRange (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) p →
      scratchRet c.m0 (c.S + fsz) p := fun p hp ↦
    (stack_scratch h).mp (inRange_mono (by rwa [hlo] at hp) (by omega))
  have hfo := objFrame h hn hk hrsp (o := 616) (n := 32) (by decide) (by decide) (by decide)
  have hnwK : NoWrap (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) := by
    unfold NoWrap
    rw [hlo, hlt]
    omega
  have hnwG := (h.statics.2.2.1 _ hgr).1
  have hnwP := (h.statics.2.2.1 _ hpr).1
  have hbyte : ∀ {a : BitVec 64} {v : UInt8}, BytesAt d.dmem a (List.replicate 16 v) →
      NoWrap a 16 → ∀ p, InRange a 16 p → d.dmem.get? p = some v := fun hby hnw p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hp
    rw [hby i (by simpa using hi), List.getElem_replicate]
  refine ⟨⟨fun r hr ↦ ?_, .cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h ↦ by cases h) .nil)))⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hfo.2.1
    · exact hnwK
    · exact hnwG
    · exact hnwP
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hfo.2.2.1
    · exact apart_by hfo.2.1 hnwG (by simp) (by simp) (fun _ ↦ map_scratch h)
        (fun _ hp ↦ (static_in h hgr hp).1) fun _ h1 h2 ↦ h2 h1
    · exact apart_by hfo.2.1 hnwP (by simp) (by simp) (fun _ ↦ map_scratch h)
        (fun _ hp ↦ (static_in h hpr hp).1) fun _ h1 h2 ↦ h2 h1
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact apart_by hnwK hnwG (by simp [ProverAsm.Statement.TranscriptTier.stackRegion]) (by simp) hstk (fun _ hp ↦ (static_in h hgr hp).1)
        fun _ h1 h2 ↦ h2 h1
    · exact apart_by hnwK hnwP (by simp [ProverAsm.Statement.TranscriptTier.stackRegion]) (by simp) hstk (fun _ hp ↦ (static_in h hpr hp).1)
        fun _ h1 h2 ↦ h2 h1
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact apart_by hnwG hnwP (by simp) (by simp) (hbyte het hnwG) (hbyte hpool hnwP)
      fun _ h1 h2 ↦ by rw [h1] at h2; exact absurd (Option.some.inj h2) (by decide)
  · rintro p ⟨r, hr, hin⟩
    simp only [HashTable.poolRegions, rehashPools, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, List.length_replicate] at hr
    rcases hr with rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hfo.2.1 hin
      exact hfo.2.2.2.1 i hi
    · exact fun ho ↦ (static_in h hpr hin).2 (hn.2.2.2 _ ho)

/-- **The empty table at `608(%rsp)` at `r67`'s call**: the cut's words, which the walk leaves. -/
theorem r67_table {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c r67 (PR67 c) g s)
    {s1 : MachineState} (hm : Match (r67.envAt c.k g s.data) wR67.S0 s1.data)
    (het : EmptyTableAt s1.data.dmem) :
    HashTable.RawTableAtBy 32 hintE s1.data.dmem (c.base + BitVec.ofNat 64 616)
      (Kraken.label! emptyGroupLabel).toBitVec emptyRT := by
  have hword : ∀ X v, slot X + 8 ≤ fsz + 8 → (⟨0, slot X, 8, v⟩ : Write) ∈ r67.words →
      (∀ t < 8, findWrite 0 (slot X + t) wR67.S0.mem = none) →
      WordAt s1.data.dmem (c.base + BitVec.ofNat 64 (slot X)) 8
        (v.eval (r67.envAt c.k g s.data)).toNat :=
    fun X v hX hw hf ↦ cut_word rfl hA hm hX hw hf
  have hma : ∀ o, c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 o =
      c.base + BitVec.ofNat 64 (slot (608 + o)) := fun o ↦ by
    rw [Repr.addr_add, show 616 + o = slot (608 + o) by simp only [slot]; omega]
  exact emptyRT_at het
      (hword 608 (.label emptyGroupLabel) (by decide) (by decide +kernel) (by decide +kernel))
      (by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hma]
        exact hword 616 (.lit 0) (by decide) (by decide +kernel) (by decide +kernel))
      (by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hma]
        exact hword 624 (.lit 0) (by decide) (by decide +kernel) (by decide +kernel))
      (by
        rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, hma]
        exact hword 632 (.lit 0) (by decide) (by decide +kernel) (by decide +kernel))

/-- **`reserve_rehash`'s precondition at the call from `r67`**: the empty table at `608(%rsp)` (the
cut's words, which the walk leaves), `RandomState`'s keys in RDX and RCX, the lists (at least one)
in RSI, R8 `0`. -/
theorem r67_pre (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c r67 (PR67 c) g s)
    {s1 : MachineState} (hm : Match (r67.envAt c.k g s.data) wR67.S0 s1.data) {σ : RtState}
    (hn : RtNow c.rc σ s1.data.dmem) (hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem)
    (hrsp : rspOf s1.data = c.base) (hdf1 : s1.data.df = false)
    (hag1 : StKept c (staticsIn c.m0.dmem) s1.data.dmem) :
    HashTable.TablePre 32 hintE (c.H (reg s1.data .rdx) (reg s1.data .rcx)) rehashPools
      (fun m ↦ emptyRT.mask = 0 ∧ 1 ≤ (reg m .rsi).toNat ∧ reg m .rdx = reg s1.data .rdx ∧
        reg m .rcx = reg s1.data .rcx ∧ reg m .r8 = 0#64)
      c.rt c.S σ (Kraken.label! emptyGroupLabel).toBitVec emptyRT (fun _ ↦ none) s1.data := by
  have hne := hA.p.2
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 616 :=
    leaf_ptr0 (A := r67) rfl hA.fixed hm (r := .rdi) (o := 616) (by decide +kernel)
  have hrsi : reg s1.data .rsi = g 140 := hm.regs .rsi (.var 140) (by decide +kernel)
  have hr8 : reg s1.data .r8 = 0#64 := hm.regs .r8 (.lit 0) (by decide +kernel)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpools, het⟩ := h.statics.2.1 s1.data.dmem hag1.1
  have hraw := r67_table hA hm het
  have hmemP : ((".LCPI5_0" : Label), List.replicate 16 (0x80 : UInt8)) ∈
      rehashPools ++ insertPools ++ decodeHintPools :=
    List.mem_append_left _ (List.mem_append_left _ (by unfold rehashPools; exact List.mem_singleton_self _))
  have hpool : BytesAt s1.data.dmem (Kraken.label! ".LCPI5_0").toBitVec (List.replicate 16 0x80) :=
    (hpools _ hmemP).1
  obtain ⟨hdisj, hnot⟩ := r67_disj h hn hk1 hrsp het.2.2.1 hpool
  have hfo := objFrame h hn hk1 hrsp (o := 616) (n := 32) (by decide) (by decide) (by decide)
  unfold HashTable.TablePre
  refine ⟨by call_rule hdf1, rtpre_of h hn hk1 hrsp, ?_, emptyRT_rep _, fun b hb ↦ ?_, fun p hp ↦ hpools p
    (List.mem_append_left _ (List.mem_append_left _ hp)), ?_, ?_, ?_, rfl, ?_, rfl, rfl, hr8⟩
  · rw [hrdi]
    exact hraw
  · simp [HashTable.block, emptyRT] at hb
  · rw [hrdi]
    simp only [HashTable.regions, HashTable.poolRegions, rehashPools, emptyRT, ↓reduceIte,
      List.map_cons, List.map_nil, List.length_replicate, List.cons_append, List.nil_append]
    exact hdisj
  · rw [hrdi]
    exact hnot
  · rw [hrdi]
    exact hfo.2.2.2.2
  · rw [hrsi]
    have : (g 140).toNat ≠ 0 := fun h0 ↦ hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    omega

/-- **After `reserve_rehash` from `r67`**, granted or refused: given what it wrote within the
table's header and the runtime's post, `SBase` with the new blocks and every instruction decoded. -/
theorem r67_post (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c r67 (PR67 c) g s)
    {s1 : MachineState} (hm : Match (r67.envAt c.k g s.data) wR67.S0 s1.data)
    (hsame : ∀ a, ¬ InLim (r67.envAt c.k g s.data) dirty0 a → s1.data.dmem.get? a = s.data.dmem.get? a)
    {σ : RtState} (hn : RtNow c.rc σ s1.data.dmem)
    (ht : TodoOk c.rc σ (nameOpBlocks g) s1.data.dmem s1.data.dmem) (hlv : LiveFrom c σ) (hth : SameThreads c.σ₀ σ)
    (hin1 : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → s1.data.dmem.get? p = c.m0.dmem.get? p)
    (hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem) (hrsp : rspOf s1.data = c.base)
    (hhole1 : HoleKept c.m0 s1.data) (hag1 : StKept c (staticsIn c.m0.dmem) s1.data.dmem)
    {s2 : MachineState} {σ' : RtState} {W : BitVec 64 → Prop} {new : List HeapBlock}
    (hrp : RtPost c.rt c.S σ σ' W s1.data s2.data)
    (hWr : ∀ a, W a → InRange (c.base + BitVec.ofNat 64 616) 32 a) (hdf2 : s2.data.df = false)
    (hown : ∀ a, σ'.own a → σ.own a ∨ (s1.data.dmem.get? a).isNone) (hlive : σ'.live.Perm (new ++ σ.live))
    (hnd : new.Nodup) (hnew : ∀ b ∈ new, 0 < b.2 ∧ ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone)
    (hhole2 : HoleKept s1.data s2.data)
    (htt' : TodoOk c.rc σ' (nameOpBlocks g) s1.data.dmem s2.data.dmem) :
    SBase c (nameOpBlocks g ++ new) s2.data ∧ PC63 c g s2.data := by
  have hrs : r67.rs.take 6 = baseRs := rfl
  have hJ0 := hA.p.1.1
  obtain ⟨-, -, -, hb⟩ := prog_len hJ0
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  have hx : (c.base + BitVec.ofNat 64 616).toNat = c.base.toNat + 616 :=
    toNat_add_ofNat _ _ (by omega)
  have hb2 := base_call h hn ht hlv hth hin1 hk1 hrsp hrp hdf2 (T := fun _ ↦ False)
    (fun a ha ↦ .inl (inFrameOf h (o := 616) (n := 32) (by decide) (by decide) (hWr a ha)))
    (fun _ h ↦ h.elim) hown hlive hnd hnew (hhole1.trans hhole2) hag1
  refine ⟨hb2, pc63_mem hJ0 (SBase.left hb2)
    (fun b hbm i hi ↦ ((htt'.2 b hbm).2.2.1 i hi).trans
      (todo_same h hrs hA hb (by decide +kernel) hsame hbm hi))
    (fun p hp hm0 ↦ (keep_post hrp hn hk1 hrsp hm0 (h.areas p hp).1
        (fun hB ↦ (h.areas p hp).2.1 ((stack_scratch h).mp (below_stack h hB)))
        fun hW ↦ (h.areas p hp).2.1 (map_scratch h (hWr _ hW))).trans
      (hin1 p hp hm0 |>.trans (hb.2.2.1 p hp hm0).symm))
    (fun o ho ↦ ?_) fun _ _ ↦ rfl⟩
  have hy : (c.base + BitVec.ofNat 64 (slot 152 + o)).toNat = c.base.toNat + (slot 152 + o) :=
    toNat_add_ofNat _ _ (by simp only [slot]; omega)
  rw [keep_post hrp hn hk1 hrsp (held_frame h (by simp only [slot, fsz]; omega)).1
    (held_frame h (by simp only [slot, fsz]; omega)).2.1
    (frame_not_below h (by simp only [slot, fsz]; omega)) fun hW ↦ by
      have := hWr _ hW
      rw [inRange_iff (by omega), hx, hy] at this
      simp only [slot] at this
      omega]
  exact leaf_frame rfl hA hm (by simp only [slot, fsz]; omega) (r67_pl o ho)

/-- The ghosts after `reserve_rehash` from `r67`, below `144` but the table's and the keys': as
before. -/
theorem r67_ghosts {g : Nat → BitVec 64} {d : MachineData} {s2 : MachineData} {k : Nat}
    (hk : k < 144) (hk' : k < 44 ∨ 49 < k) :
    gC σ67R [(.rax, 146)] rrM (r67.envAt c.k g d) s2 k = g k := by
  rw [gCsv (by simp; omega) (by simp [rrM]; omega)]
  show (sv σ67R k).eval _ = _
  rw [r67_low k hk hk']
  rfl

/-- **`r67`'s walk**: `reserve_rehash` for the lists, from the empty table at `608(%rsp)`, its
return at `rR`. -/
theorem stepR67 (h : SHyp c) (hp : Placed code c.k) (hrh : HintsRehashSpec c.H c.rt c.S)
    {Q : MachineState → Prop}
    (kRR : ∀ g s, AtS c rR (PRR c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c r67 (PR67 c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : r67.rs.take 6 = baseRs := rfl
  obtain ⟨⟨hJ, lists, hle, hchk, h140⟩, hne⟩ := hA.p
  obtain ⟨-, -, -, hb⟩ := prog_len hJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpl⟩ := hJ
  have hb0 : (r67.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (r67.envAt c.k g s.data) (withPL r67) s.data :=
    (hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1).withKnownBytes
      fun i hi ↦ by rw [hb0]; exact (hpl i hi).2
  refine walk_then hp wR67 hA.wf ⟨rfl, trivial⟩ hA.pc hm0 ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hw : writesWithin wR67.S0 dirty0 = true := by decide +kernel
  obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
  obtain ⟨hdf1, ⟨σ, hn, ht, hlv, hth⟩, hin1, hhole1, hag1⟩ := hb1
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  have hrsp : rspOf s1.data = c.base := by
    have := leaf_ptr0 (A := r67) rfl hA.fixed hm (r := .rsp) (o := 0) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 616 :=
    leaf_ptr0 (A := r67) rfl hA.fixed hm (r := .rdi) (o := 616) (by decide +kernel)
  have hrsi : reg s1.data .rsi = g 140 := hm.regs .rsi (.var 140) (by decide +kernel)
  refine (call_step h hrs rfl hA (fun r b n h6 hr ↦ absurd (regions_lt hr) (by
      show ¬ r < 6
      omega)) hm hpc (todo := nameOpBlocks g) hn hth hk1 hrsp
    (hrh (reg s1.data .rdx) (reg s1.data .rcx) σ (Kraken.label! emptyGroupLabel).toBitVec emptyRT
      (fun _ ↦ none)) (r67_pre h hA hm hn hk1 hrsp hdf1 hag1) rfl (σs := σ67R) (res := [(.rax, 146)])
    (resM := rrM) (lim := dirty0) (clim := [(0, 616, 648)]) (G := fun _ ↦ False) (fun _ h ↦ h.elim)
    (by decide +kernel) (by decide) rfl rfl (by decide +kernel) fun s2 hq ↦ ?_).bind
    fun s2 h2 ↦ kRR _ s2 h2
  obtain ⟨hres, hhole2⟩ := hq
  have hx : (c.base + BitVec.ofNat 64 616).toNat = c.base.toNat + 616 :=
    toNat_add_ofNat _ _ (by omega)
  -- What `reserve_rehash` writes, the table's header, is the call's range.
  have hW0 : ∀ {W : BitVec 64 → Prop}, (∀ a, W a → InRange (c.base + BitVec.ofNat 64 616) 32 a) →
      ∀ a, W a → InLim (r67.envAt c.k g s.data) [(0, 616, 648)] a := fun hWr a ha ↦ by
    have := hWr a ha
    rw [inRange_iff (by omega), hx] at this
    exact ⟨(0, 616, 648), List.mem_singleton_self _, c.base, fsz + 8, base0 rfl hA.fixed s.data _,
      by simp only; omega, by simp only; omega⟩
  -- A block `start` owns is not the header.
  have hnf : ∀ b ∈ nameOpBlocks g, ∀ j < b.2,
      ¬ InRange (c.base + BitVec.ofNat 64 616) 32 (b.1 + BitVec.ofNat 64 j) := fun b hbm j hj hx ↦
    (held_inFrame h (inFrameOf h (o := 616) (n := 32) (by decide) (by decide) hx)).not_fresh
      ((ht.2 b hbm).2.1 j hj)
  have hblk0 : HashTable.block 32 (Kraken.label! emptyGroupLabel).toBitVec emptyRT.mask = [] := rfl
  have hlt32 := hints_lt h
  have h140n : (g 140).toNat = lists := by rw [h140, toNat_ofNat_lt (by omega)]
  rcases hres with ⟨hrax, hdf2, σ', ctrl', t', hrp, hown', hraw', hrep', hadd, -, hlive', hmv, -, -⟩ |
    ⟨hrax, hdf2, σ', hrp, hng, hlive', hrf⟩
  · -- Granted: a table with room for the lists, in a block of `start`'s.
    have hWr : ∀ a, (InRange (reg s1.data .rdi) 32 a ∨
        InRegions (HashTable.block 32 (Kraken.label! emptyGroupLabel).toBitVec emptyRT.mask) a) →
        InRange (c.base + BitVec.ofNat 64 616) 32 a := fun a ha ↦
      ha.elim (fun ha ↦ by rwa [hrdi] at ha) fun ⟨r, hr, _⟩ ↦ by rw [hblk0] at hr; cases hr
    have hrp := hrp.toPost fun a ⟨r, hr, _⟩ ↦ by rw [hblk0] at hr; cases hr
    have hown : ∀ a, σ'.own a → σ.own a ∨ (s1.data.dmem.get? a).isNone := fun a ha ↦ by
      rcases hown' a ha with h' | h' | ⟨r, hr, _⟩
      · exact .inl h'
      · exact .inr h'
      · rw [hblk0] at hr
        cases hr
    have hlive : σ'.live.Perm (HashTable.block 32 ctrl' t'.mask ++ σ.live) := by
      rw [hblk0] at hlive'
      exact hlive'
    refine ⟨σ', _, hrp, fun a ha ↦ .inl (hW0 hWr a ha), hown, fun b hbm ↦ ⟨
      hlive.mem_iff.mpr (List.mem_append_right _ (ht.2 b hbm).1), fun j hj hW ↦ hnf b hbm j hj (hWr _ hW)⟩,
      fun _ _ htt _ ↦ ?_⟩
    have hnew : ∀ b ∈ HashTable.block 32 ctrl' t'.mask, 0 < b.2 ∧ ∀ i < b.2,
        σ.own (b.1 + BitVec.ofNat 64 i) ∨ (s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone :=
      fun b hbm ↦ by
        refine ⟨?_, fun i hi ↦ ?_⟩
        · unfold HashTable.block at hbm
          split at hbm
          · cases hbm
          · rw [List.mem_singleton] at hbm
            subst hbm
            simp only
            omega
        · rcases hmv with hmv | hmv
          · rw [hmv, hblk0] at hbm
            cases hbm
          · rcases ((hmv b hbm).2.2 i hi).1 with h' | h' | ⟨r, hr, _⟩
            · exact .inl h'
            · exact .inr h'
            · rw [hblk0] at hr
              cases hr
    have hnd : (HashTable.block 32 ctrl' t'.mask).Nodup := by
      unfold HashTable.block
      split <;> simp
    obtain ⟨hb2, hJ2⟩ := r67_post h hA hm hsame hn ht hlv hth hin1 hk1 hrsp hhole1 hag1 hrp hWr hdf2
      hown hlive hnd hnew hhole2 (htt (TodoOk.self ht))
    have h44 : gC σ67R [(.rax, 146)] rrM (r67.envAt c.k g s.data) s2.data 44 =
        word s2.data.dmem (c.base + BitVec.ofNat 64 616) := by
      show word _ ((r67.envAt c.k g s.data).base 0 + _) = _
      rw [hb0]
    rw [hrdi] at hraw'
    have hctrl : word s2.data.dmem (c.base + BitVec.ofNat 64 616) = ctrl' :=
      word_of_wordAt8 hraw'.ptr
    have hnb : nameOpBlocks (gC σ67R [(.rax, 146)] rrM (r67.envAt c.k g s.data) s2.data) =
        nameOpBlocks g := by
      unfold nameOpBlocks
      rw [r67_ghosts (by omega) (by omega), r67_ghosts (by omega) (by omega),
        r67_ghosts (by omega) (by omega), r67_ghosts (by omega) (by omega)]
    have hl0 : lists ≠ 0 := fun h0 ↦ hne (by rw [h140, h0])
    rw [hrsi, h140n] at hadd
    refine ⟨hJ2.congr' fun k hk ↦ r67_ghosts (by omega) (by omega), lists, hchk,
      .inl ⟨hrax, t', ?_, ?_, rep_none hrep', fun h0 ↦ ?_, hadd⟩⟩
    · rw [hnb, h44, hctrl]
      exact hb2
    · rw [h44, hctrl]
      exact hraw'
    · have := (hrep'.empty h0).2.1
      omega
  · -- Refused: the table as it was, its mask `0`.
    refine ⟨σ', _, hrp, fun a ha ↦ ha.elim, hng, fun b hbm ↦ ⟨by rw [hlive']; exact (ht.2 b hbm).1,
      fun _ _ h ↦ h⟩, fun _ _ htt _ ↦ ?_⟩
    obtain ⟨-, hJ2⟩ := r67_post h hA hm hsame hn ht hlv hth hin1 hk1 hrsp hhole1 hag1 hrp
      (new := []) (fun _ h ↦ h.elim) hdf2 hng (.of_eq (by rw [hlive']; rfl)) List.nodup_nil
      (fun _ h ↦ by cases h) hhole2 (htt (TodoOk.self ht))
    have h45 : gC σ67R [(.rax, 146)] rrM (r67.envAt c.k g s.data) s2.data 45 =
        word s2.data.dmem (c.base + BitVec.ofNat 64 624) := by
      show word _ ((r67.envAt c.k g s.data).base 0 + _) = _
      rw [hb0]
    refine ⟨hJ2.congr' fun k hk ↦ r67_ghosts (by omega) (by omega), lists, hchk, .inr ⟨hrax, ?_, hrf (by rw [hrsi, h140n]; omega)⟩⟩
    rw [h45]
    refine word_of_wordAt8 (x := 0#64) ((cut_word (A := r67) rfl hA hm (X := 616) (v := .lit 0)
      (by decide) (by decide +kernel) (by decide +kernel)).of_agree fun i hi ↦ ?_)
    rw [Repr.addr_add]
    exact keep_post hrp hn hk1 hrsp (held_frame h (by simp only [slot, fsz]; omega)).1
      (held_frame h (by simp only [slot, fsz]; omega)).2.1
      (frame_not_below h (by simp only [slot, fsz]; omega)) id

/-- **`rR`'s walk**: `reserve_rehash` refused, to `errMap` with `ALLOC_FAILED`; granted, to
`group`. -/
theorem stepRR (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kM : ∀ g s, AtS c errMap (PErrMap c) g s → Eventually (step1 Host.exe) Q s)
    (kG : ∀ g s, AtS c group (PGroup c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c rR (PRR c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : rR.rs.take 6 = baseRs := rfl
  obtain ⟨hJ, lists, hchk, hres⟩ := hA.p
  have hJ0 := hJ
  obtain ⟨prog, hmp, hplen, hb⟩ := prog_len hJ
  obtain ⟨-, -, -, -, -, -, hg, -, -, -, hpl⟩ := hJ
  have hchk' : checkPcs prog.length c.ct.hints none 0 = pure lists := by rw [hplen]; exact hchk
  have hb0 : (rR.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (rR.envAt c.k g s.data) (withPL rR) s.data :=
    (hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1).withKnownBytes
      fun i hi ↦ by rw [hb0]; exact (hpl i hi).2
  -- The map's table's 32 bytes at the leaf: as at `rR`.
  have hmap : ∀ {s1 : MachineState}, Match (rR.envAt c.k g s.data) wRR.S0 s1.data → ∀ i < 32,
      s1.data.dmem.get? (c.mapA + BitVec.ofNat 64 i) = s.data.dmem.get? (c.mapA + BitVec.ofNat 64 i) :=
    fun hm i hi ↦ by
      rw [show c.mapA + BitVec.ofNat 64 i = c.base + BitVec.ofNat 64 (slot 608 + i) by
        unfold SC.mapA; exact Repr.addr_add _ _ _]
      exact leaf_frame rfl hA hm (by simp only [slot, fsz]; omega) (rR_map i hi)
  have e0 : (SBool.cmp .eq .W64 (.var 146) (.lit 18446744073709551615)).eval (rR.envAt c.k g s.data) =
      decide (g 146 = BitVec.ofNat 64 (2 ^ 64 - 1)) := ev_eqW64 _ _ _
  refine walk_then hp wRR hA.wf ⟨trivial, trivial, trivial⟩ hA.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Refused: to `errMap`, `ALLOC_FAILED`, the map the empty one.
    have e : (SBool.cmp .eq .W64 (.var 146) (.lit 18446744073709551615)).not.eval
        (rR.envAt c.k g s.data) = true := hc.1
    rw [ev_not, e0] at e
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at e
    obtain ⟨-, h45, hrf⟩ := hres.resolve_left fun hr ↦ e hr.1
    obtain ⟨e29, e30, e31, e33, e34⟩ := rM_sv
    refine kM _ s1 (edge_step h hrs hA hb hm hpc (B := errMap) (σs := σOf errMap wRR.S0) (p := 6)
      (lim := dirty0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hb1 _ ↦ ?_)
    have hmask : fieldOf s1.data.dmem c.mapA 1 = 0 := by
      unfold fieldOf
      rw [ProverX64V3Clmul.Shim.wordOf_congr (d := s.data.dmem) fun t ht ↦ by
          rw [Repr.addr_add]; exact hmap hm (8 * 1 + t) (by omega),
        show c.mapA + BitVec.ofNat 64 (8 * 1) = c.base + BitVec.ofNat 64 (slot 616) by
          unfold SC.mapA; exact Repr.addr_add _ _ _,
        frame_word (A := rR) rfl hA (X := 616) (j := 45) (by decide), h45]
      rfl
    have hnb : nameOpBlocks (gOf (σOf errMap wRR.S0) (rR.envAt c.k g s.data)) = nameOpBlocks g := by
      unfold nameOpBlocks
      rw [gOf_var e30, gOf_var e31, gOf_var e33, gOf_var e34]
      rfl
    have hhb : ProverAsm.Model.End.hintsBlocks s1.data.dmem c.mapA = [] := by
      unfold ProverAsm.Model.End.hintsBlocks
      simp only [hmask, ↓reduceIte]
    refine ⟨[true, true, false], allocFailed, ⟨leads_map_fail h hmp hchk', fun _ ↦ hrf⟩, ?_, by decide, ?_,
      fun h0 ↦ absurd hmask h0⟩
    · show ((sv (σOf errMap wRR.S0) 29).eval _).toNat = _
      rw [e29]
      rfl
    · rw [hhb, List.append_nil, hnb]
      exact hb1
  · -- Granted: to `group`.
    have e : (SBool.cmp .eq .W64 (.var 146) (.lit 18446744073709551615)).not.eval
        (rR.envAt c.k g s.data) = false := hc.1
    rw [ev_not, e0] at e
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_iff] at e
    obtain ⟨-, t, hbt, hraw, hrep, hmask, hgrow⟩ := hres.resolve_right fun hr ↦ hr.1 e
    obtain ⟨e44, e36, e37, e38, e39, e40, e41, e42, e43, e50, e51⟩ := rG_sv
    have hgl : ∀ k, k < 36 → gOf σRG (rR.envAt c.k g s.data) k = g k := fun k hk ↦ gOf_range rG_low hk
    have h44 : gOf σRG (rR.envAt c.k g s.data) 44 = g 44 := gOf_var e44
    refine kG _ s1 (edge_step (A := rR) (B := group) h rfl hA hbt hm hpc (σs := σRG) (p := 6)
      (lim := dirty0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hb1 hsame ↦ ?_)
    have hJ1 := pc63_leaf h rfl rfl hA hJ0 hm (by decide +kernel) rR_pl hsame (SBase.left hb1)
      (g' := g) fun _ _ ↦ rfl
    obtain ⟨prog', hmp', -, hlen', -, hN', -, -, -, hov', -⟩ := hJ1
    obtain rfl : prog = prog' := by rw [hmp] at hmp'; exact Except.ok.inj hmp'
    have hnb : nameOpBlocks (gOf σRG (rR.envAt c.k g s.data)) = nameOpBlocks g := by
      unfold nameOpBlocks
      rw [hgl 30 (by omega), hgl 31 (by omega), hgl 33 (by omega), hgl 34 (by omega)]
    refine ⟨[true, true, true], c.A.names, prog, lists, t, leads_group' h hmp hchk',
      by rw [hchk']; rfl, by rw [hplen]; exact instrs_lt h, ?_,
      hN'.congr fun k h1 h2 ↦ hgl k (by omega), ?_, ?_, rep_none hrep, fun h0 ↦ absurd h0 hmask,
      hgrow, ?_⟩
    · rw [hnb, h44]
      exact hb1
    · unfold OpsVec at hov' ⊢
      rw [hgl 33 (by omega), hgl 34 (by omega), hgl 35 (by omega)]
      exact hov'
    · rw [h44]
      refine rawTable_keep hraw hrep (fun i hi ↦ hmap hm i hi) fun j hj ↦ ?_
      -- Control byte `j`: in the table's block, one of `start`'s.
      have hmem : (g 44 - BitVec.ofNat 64 (HashTable.ctrlOff 32 (t.mask + 1)),
          HashTable.ctrlOff 32 (t.mask + 1) + t.mask + 1 + 16) ∈
          nameOpBlocks g ++ HashTable.block 32 (g 44) t.mask := by
        apply List.mem_append_right
        unfold HashTable.block
        simp only [hmask, ↓reduceIte]
        exact List.mem_singleton_self _
      have := todo_same h hrs hA hbt (by decide +kernel) hsame hmem
        (i := HashTable.ctrlOff 32 (t.mask + 1) + j)
        (by simp only [HashTable.ctrlLen] at hj; simp only; omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · refine areasW_of h hg ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (show (sv σRG 36).eval _ = _; rw [e36]; rfl)
        | (show (sv σRG 37).eval _ = _; rw [e37]; rfl)
        | (show (sv σRG 38).eval _ = _; rw [e38]; rfl)
        | (show (sv σRG 39).eval _ = _; rw [e39]; rfl)
        | (show (sv σRG 40).eval _ = _; rw [e40]; rfl)
        | (show (sv σRG 41).eval _ = _; rw [e41]; rfl)
        | (show (sv σRG 42).eval _ = _; rw [e42]; rfl)
        | (show (sv σRG 43).eval _ = _; rw [e43]; rfl)
        | (show (sv σRG 50).eval _ = _; rw [e50]; rfl)
        | (show (sv σRG 51).eval _ = _; rw [e51]; rfl)

/-- **`r67`'s walk to its ends**: `reserve_rehash` refused, to `errMap`; granted, to `group`. -/
theorem r67Walk (h : SHyp c) (hp : Placed code c.k) (hrh : HintsRehashSpec c.H c.rt c.S)
    {Q : MachineState → Prop}
    (kM : ∀ g s, AtS c errMap (PErrMap c) g s → Eventually (step1 Host.exe) Q s)
    (kG : ∀ g s, AtS c group (PGroup c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c r67 (PR67 c) g s → Eventually (step1 Host.exe) Q s :=
  stepR67 h hp hrh (stepRR h hp kM kG)

end

end


end ProverX64V3Clmul.Shim.StartK
