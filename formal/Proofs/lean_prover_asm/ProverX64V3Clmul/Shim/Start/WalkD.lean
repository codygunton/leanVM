module

public import ProverX64V3Clmul.Shim.Start.WalkC
public import ProverX64V3Clmul.Shim.Start.PhaseD
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.EntryCuts

/-!
# `start`'s phases D and E: the `pc`s' check and the hint map's walks

The walks of `Shim/Start/EntryCuts.lean`'s cuts `c63`, `d73`, `e65`, `kR`, `rR`, each from the
cut's state with the instructions' `Vec`'s pointer and length bytes known (`OpsPL`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverAsm.Model.Execute (Op)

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
def σKG : List (Nat × Sym) := σOf group wKR.S1 ++ σAreas

/-- Into `group` from `rR`: the areas. -/
def σRG : List (Nat × Sym) := σOf group wRR.S0 ++ σAreas

/-- `reserve_rehash`'s result: RAX, the table's four words. -/
def rrM : List (Nat × Nat × Nat) := [(0, 616, 44), (0, 624, 45), (0, 632, 46), (0, 640, 47)]


section
variable [Host] {c : SC}

/-! ## Values at the leaves -/

/-- Ghosts below `n` an edge keeps. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {n : Nat}
    (hσ : (List.range n).all (fun k ↦ decide (sv σ k = .var k)) = true) {k : Nat} (hk : k < n) :
    gOf σ env k = env.vars k := by
  have := List.all_eq_true.mp hσ k (List.mem_range.mpr hk)
  show (sv σ k).eval env = _
  rw [of_decide_eq_true this]
  rfl

theorem ev_ult [Kraken.Labels] (env : Env) (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval env = BitVec.ult (a.eval env) (b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]

theorem ev_eqW64 [Kraken.Labels] (env : Env) (a b : Sym) :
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
theorem zext_bit [Kraken.Labels] (env : Env) (x : Sym) (b : SBool) :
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
    (hlow : (List.range 120).all (fun k ↦ decide (sv σs k = .var k)) = true) {o : List Bool}
    {st : Nat} (hL : Leads (start c.hd c.ct) o (fail st))
    (h29 : (gOf σs (A.envAt c.k g s.data) 29).toNat = st) (hst : st < 2 ^ 32) :
    AtS c errOps (PErrOps c) (gOf σs (A.envAt c.k g s.data)) s1 := by
  have hnb : nameOpBlocks (gOf σs (A.envAt c.k g s.data)) = nameOpBlocks g := by
    unfold nameOpBlocks
    rw [gOf_low hlow (k := 30) (by decide), gOf_low hlow (k := 31) (by decide),
      gOf_low hlow (k := 33) (by decide), gOf_low hlow (k := 34) (by decide)]
    rfl
  exact edge_step h hrs hA hb hm hpc hok hlim hcv (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq) fun hb1 _ ↦ ⟨o, st, hL, h29, hst, by rw [hnb]; exact hb1⟩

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
      fun k hk ↦ gOf_low hlow hk, lists, hle, hchk, h140⟩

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
      fun k hk ↦ gOf_low hlow hk, hi1, hi, lists, hle, hchk, h140, h141, h142, h143, h147⟩
  simp only [d73, mk, List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (gOf σs (A.envAt c.k g s.data) 103) (gOf σs (A.envAt c.k g s.data) 141) =
    (d73.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data).base 6 + BitVec.ofInt 64 0
  rw [Env.base_eq (n := 8) (b := gOf σs (A.envAt c.k g s.data) 147) rfl,
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, gOf_low hlow (k := 103) (by decide),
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
        hb1 fun k hk ↦ gOf_low hσ hk, hne, h147⟩)
    simp only [d0, mk, List.mem_singleton] at hq
    subst hq
    show gOf σC0 (c63.envAt c.k g s.data) 103 =
      (d0.envAt c.k (gOf σC0 (c63.envAt c.k g s.data)) s1.data).base 6 + BitVec.ofInt 64 0
    rw [Env.base_eq (n := 8) (b := gOf σC0 (c63.envAt c.k g s.data) 147) rfl,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, gOf_low hσ (k := 103) (by decide),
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
example : callOk2 (σOf rR wKR.S0) [(.rax, 146)] rrM kR rR 6 wKR.S0 dirty0 [(0, 616, 32)] [] = true := by
  decide +kernel
example : edgeOk2 σKG kR group 6 wKR.S1 dirty0 = true := by decide +kernel
example : edgeOk2 (σOf errMap wRR.S0) rR errMap 6 wRR.S0 dirty0 = true := by decide +kernel
example : edgeOk2 σRG rR group 6 wRR.S0 dirty0 = true := by decide +kernel
end checks

end


end ProverX64V3Clmul.Shim.Start
