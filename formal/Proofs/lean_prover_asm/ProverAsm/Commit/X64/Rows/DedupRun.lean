module

public import ProverAsm.Commit.X64.Rows.DedupFacts
public import ProverAsm.Commit.X64.Rows.DedupCuts
public import ProverAsm.Commit.X64.Rows.Blocks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.DedupCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy
import ProverAsm.Heavy

/-!
# `rows` of a codeword that keeps nothing: the run of `dedup`

`dedup_run` goes from the numbers of the sub-blocks (303 or 307) to 344: the first `w` numbers of the block are the numbers
without repeats, `w` is on the frame. `a` is the first number that the code has not read.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **In `dedup`**: `w` of the first `a` numbers are kept. -/
def CapD (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (w a : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∀ p ∈ fixN N start deep maxG nl n ps.length, g p.1 = p.2) ∧
    ∃ F, Kept (subOf ps (N - deep)) w a ps.length F ∧ Nums rt σ0 m0 ps.length F (g 24) d

section
variable (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)

/-- The scan, at the number `i`. -/
def AtF (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps i i g d ∧ i < ps.length ∧ g 28 = BitVec.ofNat 64 i ∧
    BlockPart cF g ps.length (i - 1) 16

/-- The number `i` is equal to the one before it. -/
def AtX (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps i (i + 1) g d ∧ g 28 = BitVec.ofNat 64 i ∧ g 29 = BitVec.ofNat 64 (i + 1)

/-- One number alone, before the pairs. -/
def AtO (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps i (i + 1) g d ∧ i + 1 < ps.length ∧ (ps.length - (i + 2)) % 2 = 0 ∧
    g 28 = BitVec.ofNat 64 i ∧ g 29 = BitVec.ofNat 64 (i + 1) ∧ g 31 = BitVec.ofNat 64 (i - 1) ∧
    g 32 = BitVec.ofNat 64 (ps.length - 3) ∧ BlockPart cO g ps.length (i - 1) 24

/-- Before the pairs; the code compares `i - 1` with `cnt - 3`. -/
def AtH (w a i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps w a g d ∧ (ps.length - a) % 2 = 0 ∧ 1 ≤ i ∧ 3 ≤ ps.length ∧
    i < ps.length ∧ (i - 1 = ps.length - 3 ↔ a = ps.length) ∧ g 28 = BitVec.ofNat 64 w ∧ g 29 = BitVec.ofNat 64 a ∧
    g 31 = BitVec.ofNat 64 (i - 1) ∧ g 32 = BitVec.ofNat 64 (ps.length - 3)

/-- The head of the loop over the pairs. -/
def AtL (w a : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps w a g d ∧ a + 2 ≤ ps.length ∧ g 28 = BitVec.ofNat 64 w ∧
    g 29 = BitVec.ofNat 64 a ∧ BlockPart cL g ps.length a 8

/-- The second number of a pair. -/
def AtR (i w a : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps w (a + 1) g d ∧ a + 2 ≤ ps.length ∧ g 28 = BitVec.ofNat 64 w ∧
    g 29 = BitVec.ofNat 64 a ∧ BlockPart (cR i) g ps.length (a + 1) 8

/-- The number `b` of the pair at `a` is in RCX. -/
def AtC (i w a b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps w b g d ∧ a + 2 ≤ ps.length ∧ b < ps.length ∧ g 28 = BitVec.ofNat 64 w ∧
    g 29 = BitVec.ofNat 64 a ∧ g 30 = BitVec.ofNat 64 (subOf ps (N - deep) b) ∧ BlockPart (cC i) g ps.length (w - 1) 16

/-- The end of a pair. -/
def AtE (w a : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps w (a + 2) g d ∧ g 28 = BitVec.ofNat 64 w ∧ g 29 = BitVec.ofNat 64 a

/-- The end of `dedup`. -/
def AtZ (w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps w ps.length g d ∧ g 28 = BitVec.ofNat 64 w

/-- **The end of `dedup`**, at 344: `w` numbers are kept. -/
abbrev Deduped (k S : Nat) (st : MachineState) : Prop :=
  ∃ w g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cZ (AtZ rt σ0 m0 N start deep maxG nl n ps w) g st (rtRel σ0.own)

end

variable {k : Nat} {rt : Runtime} {S N start deep maxG nl n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {msg : List K} {ps : List Nat} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {xs : List K} {wd : BitVec 64}

/-! ## The edges -/

omit [Host] in
/-- The address of the number `i`, at `o` bytes from the part that begins at the number `b`. -/
theorem num_addr {p : BitVec 64} {i b : Nat} {o : Int} (h : ((8 * i : Nat) : Int) = (8 * b : Nat) + o) :
    BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8)) =
      off p (8 * b) + BitVec.ofInt 64 o := by
  rw [ProverX64V3Clmul.Trace.add_apply, show BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8) =
    BitVec.ofNat 64 (i * 8) from (BitVec.ofNat_mul i 8).symm, off, BitVec.add_assoc]
  refine congrArg (p + ·) ?_
  rw [← BitVec.ofInt_natCast (n := 8 * b), ← BitVec.ofInt_add, ← h, BitVec.ofInt_natCast, Nat.mul_comm]

/-- **An edge** to a cut of `dedup` with a part of the block. -/
theorem to_part (hW : ArmPre rt S σ0 N n ps xs wd m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (ht : LimB c lim = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hgk : GhostsKept σs [] keep7 = true)
    {al : List (Sym × Nat × Int)} (hal : B.aliases = (.ptr 0 616, 6, 0) :: al)
    {cnt b z : Nat} (hal1 : ∀ q ∈ al, ∃ j i, q.1 = .bin .add .W64 (.var 24) (.bin .mul .W64 (.var j) (.lit 8)) ∧
      q.2.1 = 7 ∧ gOf σs (c.envAt k g st.data) j = BitVec.ofNat 64 i ∧ ((8 * i : Nat) : Int) = (8 * b : Nat) + q.2.2)
    {F : Nat → Nat} (hN : Nums rt σ0 m0 cnt F (g 24) st1.data)
    (hg : gOf σs (c.envAt k g st.data) 24 = g 24)
    (hp : BlockPart B (gOf σs (c.envAt k g st.data)) cnt b z) (hz : 0 < z) (hbn : B.born = [7])
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨⟨σ, -, -, hb⟩, -⟩ := hN
  have p2' := p2
  have hnb := (hb _ List.mem_cons_self).2.2.sub p3 hz
  rw [hg] at p2
  rw [show (g 24, 8 * cnt).1 + BitVec.ofNat 64 (8 * b) = gOf σs (c.envAt k g st.data) 33 from p2.symm] at hnb
  refine to_edge hA hc hm hpc hok ht hB hd hbd hgk hal (fun q hq => ?_)
    (fresh_new hW hS hz hB p1 hbn ((fix7 hA hc).kept fun j hj => ghostsKept_gOf hgk hj) hnb) hP
  obtain ⟨j, i, h1, h2, h3, h4⟩ := hal1 q hq
  rw [h1, h2]
  show BinOp.apply .add .W64 (gOf σs (c.envAt k g st.data) 24) (BinOp.apply .mul .W64 (gOf σs (c.envAt k g st.data) j)
    (BitVec.ofNat 64 8)) = _
  rw [h3, num_addr h4, ← p2']
  refine congrArg (· + _) (Env.base_eq (n := z) ?_).symm
  show (B.regions _)[7]? = _
  rw [Cut.regions_get, p1]
  rfl

/-- **An edge** to a cut of `dedup` with no part of the block. -/
theorem to_whole (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (ht : LimB c lim = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hgk : GhostsKept σs [] keep7 = true)
    (hal : B.aliases = [(.ptr 0 616, 6, 0)]) (hrs : B.rs = rs1)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) :=
  to_edge hA hc hm hpc hok ht hB hd hbd hgk hal (fun q hq => by cases hq) (fresh2_none (by rw [hrs]; decide)) hP

/-- `j` less. -/
theorem pred_ev {env : Env} {a : Sym} {m j L : Nat} (h : a.eval env = BitVec.ofNat 64 m) (hj : j ≤ m)
    (hL : BitVec.ofNat 64 j + BitVec.ofNat 64 L = 0#64) :
    (Sym.bin .add .W64 a (.lit L)).eval env = BitVec.ofNat 64 (m - j) := by
  obtain ⟨b, rfl⟩ : ∃ b, m = b + j := ⟨m - j, by omega⟩
  show a.eval env + BitVec.ofNat 64 L = _
  rw [h, BitVec.ofNat_add, BitVec.add_assoc, hL, BitVec.add_zero, Nat.add_sub_cancel]

/-- The parity test before the pairs. -/
theorem parity_ev {env : Env} {a b : Sym} {m i : Nat} (ha : a.eval env = BitVec.ofNat 64 m)
    (hb : b.eval env = BitVec.ofNat 64 i) (hi : i ≤ m) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .sub .W32 (.un .trunc .W32 a) b) (.lit 1)) (.lit 0)).eval env =
      decide ((m - i) % 2 = 0) := by
  show (low .W8 (BinOp.apply .and .W8 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (a.eval env)) (b.eval env))
    (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0)) = _
  rw [ha, hb]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  simp [Nat.and_one_is_mod]
  trace_state
  omega

/-! ## The state across a leaf -/

theorem CapD.ghosts {w a : Nat} {G : Nat → BitVec 64} {d : MachineData}
    (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g d) (hG : ∀ j ∈ [24, 21, 22, 23, 25, 36, 38, 39, 40], G j = g j) :
    CapD rt σ0 m0 N start deep maxG nl n ps w a G d := by
  obtain ⟨h1, h2, F, h3, h4⟩ := h
  refine ⟨h1, fixN_of h2 fun j hj => hG j (List.mem_cons_of_mem _ hj), F, h3, ?_⟩
  rw [hG 24 List.mem_cons_self]
  exact h4

theorem CapD.cnt {w a : Nat} {d : MachineData} (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g d) :
    g 21 = BitVec.ofNat 64 ps.length := h.2.1 (21, BitVec.ofNat 64 ps.length) (by simp [fixN])

theorem CapD.bounds {w a : Nat} {d : MachineData} (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g d) :
    0 < w ∧ w ≤ a ∧ a ≤ ps.length := by
  obtain ⟨-, -, F, h3, -⟩ := h
  exact ⟨h3.pos, h3.le, h3.bound⟩

/-- A number of the block, in a cut's part. -/
theorem part_num {d : MachineData} {cnt b z : Nat} {F : Nat → Nat} (hN : Nums rt σ0 m0 cnt F (g 24) d)
    (hp : BlockPart c g cnt b z) {t : Nat} (ht : 8 * t + 8 ≤ z) :
    (Sym.load 7 (8 * t) 8).eval (c.envAt k g d) = BitVec.ofNat 64 (F (b + t)) := by
  obtain ⟨p1, p2, p3⟩ := hp
  have h := hN.2 (b + t) (by omega)
  have hb : (c.envAt k g d).base 7 = g 33 := Env.base_eq (n := z) (show (c.regions g)[7]? = _ by
    rw [Cut.regions_get, p1]; rfl)
  refine load_usize hb ?_
  rw [p2, off, addr_add, show 8 * b + 8 * t = 8 * (b + t) by omega]
  exact h

/-- The last number kept is the last number read. -/
theorem CapD.last {w a : Nat} {d : MachineData} (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g d) {z : Nat}
    (hp : BlockPart c g ps.length (w - 1) z) (hz : 8 ≤ z) :
    (Sym.load 7 0 8).eval (c.envAt k g d) = BitVec.ofNat 64 (subOf ps (N - deep) (a - 1)) := by
  obtain ⟨-, -, F, h3, h4⟩ := h
  rw [← h3.last]
  exact part_num h4 hp (t := 0) hz

/-- A number that the code has not read is in place. -/
theorem CapD.num {w a b z t : Nat} {d : MachineData} (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g d)
    (hp : BlockPart c g ps.length b z) (hz : 8 * t + 8 ≤ z) (hb : a ≤ b + t) :
    (Sym.load 7 (8 * t) 8).eval (c.envAt k g d) = BitVec.ofNat 64 (subOf ps (N - deep) (b + t)) := by
  obtain ⟨-, -, F, h3, h4⟩ := h
  rw [← h3.rest _ hb]
  exact part_num h4 hp hz

section
variable {Sy : SState} {st1 : MachineState} {w a b z : Nat}

/-- A leaf that writes the frame only. -/
theorem CapD.same (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g st.data)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hm : Match (c.envAt k g st.data) Sy st1.data) (hp : BlockPart c g ps.length b z ∨ c.rs = rs1)
    (hw : writesWithin Sy [(0, 0, 608)] = true) : CapD rt σ0 m0 N start deep maxG nl n ps w a g st1.data := by
  obtain ⟨h1, h2, F, h3, h4⟩ := h
  exact ⟨(df_leaf hm).trans h1, h2, F, h3, h4.same (hW.toArmPre.ctx hS) hA hc (hW.toArmPre.std7' hS hc hA) hm hp hw⟩

/-- The next number is equal to the last one. -/
theorem CapD.skip {d : MachineData} (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g d) (ha : a < ps.length)
    (he : subOf ps (N - deep) a = subOf ps (N - deep) (a - 1)) :
    CapD rt σ0 m0 N start deep maxG nl n ps w (a + 1) g d := by
  obtain ⟨h1, h2, F, h3, h4⟩ := h
  exact ⟨h1, h2, F, h3.skip ha (he.trans h3.last.symm), h4⟩

/-- In the scan the next number is another one. -/
theorem CapD.scan {d : MachineData} (h : CapD rt σ0 m0 N start deep maxG nl n ps a a g d) (ha : a < ps.length)
    (he : subOf ps (N - deep) a ≠ subOf ps (N - deep) (a - 1)) :
    CapD rt σ0 m0 N start deep maxG nl n ps (a + 1) (a + 1) g d := by
  obtain ⟨h1, h2, F, h3, h4⟩ := h
  exact ⟨h1, h2, F, h3.scan ha fun e => he (e.trans h3.last), h4⟩

/-- A leaf that writes the next number after the last one kept. -/
theorem CapD.push (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g st.data)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hm : Match (c.envAt k g st.data) Sy st1.data) (hp : BlockPart c g ps.length (w - 1) z) (hz : 16 ≤ z)
    (hw : writesWithin Sy [(0, 0, 608), (7, 8, 16)] = true) {v : Sym}
    (hf : ∀ u < 8, findWrite 7 (8 + u) Sy.mem = some (v, u)) (ha : a < ps.length)
    (hv : v.eval (c.envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) a))
    (he : subOf ps (N - deep) a ≠ subOf ps (N - deep) (a - 1)) :
    CapD rt σ0 m0 N start deep maxG nl n ps (w + 1) (a + 1) g st1.data := by
  obtain ⟨h1, h2, F, h3, h4⟩ := h
  have h5 := h4.write (hW.toArmPre.ctx hS) hA hc (hW.toArmPre.std7' hS hc hA) hm hp hz hw hf
  have := h3.pos
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sub_lt hW a ha), show w - 1 + 1 = w by omega] at h5
  exact ⟨(df_leaf hm).trans h1, h2, _, h3.push ha fun e => he (e.trans h3.last), h5⟩

end

section
variable {Sy : SState} {st1 : MachineState} {w a b z : Nat}

/-- `to_part` with the state. -/
theorem to_partD (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (ht : LimB c lim = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hgk : GhostsKept σs [] keep7 = true)
    {al : List (Sym × Nat × Int)} (hal : B.aliases = (.ptr 0 616, 6, 0) :: al)
    (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g st1.data)
    (hgk2 : GhostsKept σs [] [24, 21, 22, 23, 25, 36, 38, 39, 40] = true)
    (hal1 : ∀ q ∈ al, ∃ j i, q.1 = .bin .add .W64 (.var 24) (.bin .mul .W64 (.var j) (.lit 8)) ∧
      q.2.1 = 7 ∧ gOf σs (c.envAt k g st.data) j = BitVec.ofNat 64 i ∧ ((8 * i : Nat) : Int) = (8 * b : Nat) + q.2.2)
    (hp : BlockPart B (gOf σs (c.envAt k g st.data)) ps.length b z) (hz : 0 < z) (hbn : B.born = [7])
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : CapD rt σ0 m0 N start deep maxG nl n ps w a (gOf σs (c.envAt k g st.data)) st1.data →
      BlockPart B (gOf σs (c.envAt k g st.data)) ps.length b z → P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  have h1 := h.ghosts (G := gOf σs (c.envAt k g st.data)) fun j hj => ghostsKept_gOf hgk2 hj
  obtain ⟨-, -, F, -, hN⟩ := h
  exact to_part hW.toArmPre hS hA hc hm hpc hok ht hB hd hbd hgk hal hal1 hN (ghostsKept_gOf hgk2 List.mem_cons_self) hp
    hz hbn (hP h1 hp)

/-- `to_whole` with the state. -/
theorem to_wholeD (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (ht : LimB c lim = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hgk : GhostsKept σs [] keep7 = true)
    (hal : B.aliases = [(.ptr 0 616, 6, 0)]) (hrs : B.rs = rs1)
    (h : CapD rt σ0 m0 N start deep maxG nl n ps w a g st1.data)
    (hgk2 : GhostsKept σs [] [24, 21, 22, 23, 25, 36, 38, 39, 40] = true)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : CapD rt σ0 m0 N start deep maxG nl n ps w a (gOf σs (c.envAt k g st.data)) st1.data →
      P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) :=
  to_whole hA hc hm hpc hok ht hB hd hbd hgk hal hrs (hP (h.ghosts fun _ hj => ghostsKept_gOf hgk2 hj))

end

/-- The ghost of a part: the number `i`, `t` bytes further. -/
theorem part_at {env : Env} {p : BitVec 64} {j i b t : Nat} (h24 : env.vars 24 = p) (h : env.vars j = BitVec.ofNat 64 i)
    (ht : 8 * i + t = 8 * b) : (Sym.bin .add .W64 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var j) (.lit 8)))
      (.lit t)).eval env = off p (8 * b) := by
  show env.vars 24 + env.vars j * BitVec.ofNat 64 8 + BitVec.ofNat 64 t = _
  rw [h24, h, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add, show i * 8 + t = 8 * b by omega]

theorem part_before' {env : Env} {p : BitVec 64} {j i L : Nat} (hL : BitVec.ofNat 64 8 + BitVec.ofNat 64 L = 0#64)
    (h24 : env.vars 24 = p) (h : env.vars j = BitVec.ofNat 64 i) (hi : 0 < i) :
    (Sym.bin .add .W64 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var j) (.lit 8))) (.lit L)).eval env =
      off p (8 * (i - 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, i = b + 1 := ⟨i - 1, by omega⟩
  show env.vars 24 + env.vars j * BitVec.ofNat 64 8 + BitVec.ofNat 64 L = _
  rw [h24, h, ← BitVec.ofNat_mul, show (b + 1) * 8 = 8 * b + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc,
    BitVec.add_assoc (BitVec.ofNat 64 (8 * b)), hL, BitVec.add_zero]
  rfl

/-- The ghost of a part: the number before `i`. -/
theorem part_before {env : Env} {p : BitVec 64} {j i : Nat} (h24 : env.vars 24 = p) (h : env.vars j = BitVec.ofNat 64 i)
    (hi : 0 < i) : (Sym.bin .add .W64 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var j) (.lit 8)))
      (.lit 18446744073709551608)).eval env = off p (8 * (i - 1)) :=
  part_before' (by decide +kernel) h24 h hi

section
variable {w a : Nat}

sym_walk wDL := run code jtD cutsD 465 cL.S

/-- The first number of a pair is read. -/
theorem cL_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cL (AtL rt σ0 m0 N start deep maxG nl n ps w a) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (cC 468)
      (AtC rt σ0 m0 N start deep maxG nl n ps 468 w a a) g st' (rtRel σ0.own)) st := by
  have hc : Std1 cL = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, ha, h28, h29, hB⟩ := hA.p
  obtain ⟨hw0, hwa, -⟩ := hD.bounds
  have l := hD.num (k := k) hB (t := 0) (by decide) (Nat.le_refl _)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDL ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · exact .done _ ⟨_, to_partD hW hS hA hc hm (B := cC 468) hpc (σs := [(30, .load 7 0 8), (33, .bin .add .W64
      (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 28) (.lit 8))) (.lit 18446744073709551608))]) (lim := [(0, 0,
      608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl (hD.same hW hS hA hc hm (.inl hB)
          (by decide +kernel)) (by decide +kernel) (b := w - 1)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨28, _, rfl, rfl, h28, by dsimp only; omega⟩) ⟨rfl, part_before rfl h28 hw0, by omega⟩ (by decide) rfl
        fun h h' => ⟨h, ha, by omega, h28, h29, l, h'⟩⟩

sym_walk wDR0 := run code jtD cutsD 470 (cR 470).S

/-- The second number is read, after one that is not kept. -/
theorem cR0_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (cR 470) (AtR rt σ0 m0 N start deep maxG nl n ps 470 w a) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (cC 471)
      (AtC rt σ0 m0 N start deep maxG nl n ps 471 w a (a + 1)) g st' (rtRel σ0.own)) st := by
  have hc : Std1 (cR 470) = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, ha, h28, h29, hB⟩ := hA.p
  obtain ⟨hw0, hwa, -⟩ := hD.bounds
  have l := hD.num (k := k) hB (t := 0) (by decide) (Nat.le_refl _)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDR0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · exact .done _ ⟨_, to_partD hW hS hA hc hm (B := cC 471) hpc (σs := [(30, .load 7 0 8), (33, .bin .add .W64
      (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 28) (.lit 8))) (.lit 18446744073709551608))]) (lim := [(0, 0,
      608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl (hD.same hW hS hA hc hm (.inl hB)
          (by decide +kernel)) (by decide +kernel) (b := w - 1)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨28, _, rfl, rfl, h28, by dsimp only; omega⟩) ⟨rfl, part_before rfl h28 hw0, by omega⟩ (by decide) rfl
        fun h h' => ⟨h, ha, by omega, h28, h29, l, h'⟩⟩

sym_walk wDR1 := run code jtD cutsD 477 (cR 477).S

/-- The second number is read, after one that is kept. -/
theorem cR1_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (cR 477) (AtR rt σ0 m0 N start deep maxG nl n ps 477 w a) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (cC 478)
      (AtC rt σ0 m0 N start deep maxG nl n ps 478 w a (a + 1)) g st' (rtRel σ0.own)) st := by
  have hc : Std1 (cR 477) = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, ha, h28, h29, hB⟩ := hA.p
  obtain ⟨hw0, hwa, -⟩ := hD.bounds
  have l := hD.num (k := k) hB (t := 0) (by decide) (Nat.le_refl _)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDR1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · exact .done _ ⟨_, to_partD hW hS hA hc hm (B := cC 478) hpc (σs := [(30, .load 7 0 8), (33, .bin .add .W64
      (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 28) (.lit 8))) (.lit 18446744073709551608))]) (lim := [(0, 0,
      608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl (hD.same hW hS hA hc hm (.inl hB)
          (by decide +kernel)) (by decide +kernel) (b := w - 1)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨28, _, rfl, rfl, h28, by dsimp only; omega⟩) ⟨rfl, part_before rfl h28 hw0, by omega⟩ (by decide) rfl
        fun h h' => ⟨h, ha, by omega, h28, h29, l, h'⟩⟩

sym_walk wDC0 := run code jtD cutsD 468 (cC 468).S

/-- The first number of a pair is kept, or not. -/
theorem cC0_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (cC 468)
      (AtC rt σ0 m0 N start deep maxG nl n ps 468 w a a) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ w i, (i = 470 ∨ i = 477) ∧
      ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (cR i) (AtR rt σ0 m0 N start deep maxG nl n ps i w a) g st'
        (rtRel σ0.own)) st := by
  have hc : Std1 (cC 468) = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, ha, hb, h28, h29, h30, hB⟩ := hA.p
  obtain ⟨hw0, hwa, -⟩ := hD.bounds
  have l := hD.last (k := k) hB (by decide)
  have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval ((cC 468).envAt k g st.data) = BitVec.ofNat 64 (w + 1) :=
    add_ev (env := (cC 468).envAt k g st.data) (a := .var 28) (b := .lit 1) (n := 1) h28 rfl
  have t : (SBool.cmp .eq .W64 (.var 30) (.load 7 0 8)).eval ((cC 468).envAt k g st.data) =
      decide (subOf ps (N - deep) a = subOf ps (N - deep) (a - 1)) :=
    eq_ev (show (Sym.var 30).eval ((cC 468).envAt k g st.data) = _ from h30) l (hT _ hb) (hT _ (by omega))
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDC0 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have hne : ¬subOf ps (N - deep) a = subOf ps (N - deep) (a - 1) := by
      have h := ht.1
      change (!_) = true at h
      rw [t] at h
      simpa using h
    exact .done _ ⟨w + 1, 477, .inr rfl, _, to_partD hW hS hA hc hm (B := cR 477) hpc (σs := [(28, .bin .add .W64
      (.var 28) (.lit 1)), (33, .bin .add .W64 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 29) (.lit 8)))
      (.lit 8))]) (lim := [(0, 0, 608), (7, 8, 16)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl (hD.push hW hS hA hc hm hB
          (by decide) (by decide +kernel) (v := .var 30)
          (by decide +kernel) hb h30 hne) (by decide +kernel) (b := a + 1)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨29, _, rfl, rfl, h29, by dsimp only; omega⟩) ⟨rfl, part_at rfl h29 (by omega), by omega⟩
              (by decide) rfl
        fun h h' => ⟨h, ha, e28, h29, h'⟩⟩
  · have heq : subOf ps (N - deep) a = subOf ps (N - deep) (a - 1) := by
      have h := ht.1
      change (!_) = false at h
      rw [t] at h
      simpa using h
    exact .done _ ⟨w, 470, .inl rfl, _, to_partD hW hS hA hc hm (B := cR 470) hpc (σs := [(33, .bin .add .W64
      (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 29) (.lit 8))) (.lit 8))]) (lim := [(0, 0, 608)])
      (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl ((hD.same hW hS hA hc hm (.inl hB)
          (by decide +kernel)).skip hb heq) (by decide +kernel) (b := a + 1)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨29, _, rfl, rfl, h29, by dsimp only; omega⟩) ⟨rfl, part_at rfl h29 (by omega), by omega⟩
              (by decide) rfl
        fun h h' => ⟨h, ha, h28, h29, h'⟩⟩

sym_walk wDC1 := run code jtD cutsD 471 (cC 471).S

/-- The second number of a pair is kept, or not. -/
theorem cC1_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (cC 471) (AtC rt σ0 m0 N start deep maxG nl n ps 471 w a
      (a + 1)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ w, ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cE
      (AtE rt σ0 m0 N start deep maxG nl n ps w a) g st' (rtRel σ0.own)) st := by
  have hc : Std1 (cC 471) = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, ha, hb, h28, h29, h30, hB⟩ := hA.p
  obtain ⟨hw0, hwa, -⟩ := hD.bounds
  have l := hD.last (k := k) hB (by decide)
  have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval ((cC 471).envAt k g st.data) = BitVec.ofNat 64 (w + 1) :=
    add_ev (env := (cC 471).envAt k g st.data) (a := .var 28) (b := .lit 1) (n := 1) h28 rfl
  have t : (SBool.cmp .eq .W64 (.var 30) (.load 7 0 8)).eval ((cC 471).envAt k g st.data) =
      decide (subOf ps (N - deep) (a + 1) = subOf ps (N - deep) ((a + 1) - 1)) :=
    eq_ev (show (Sym.var 30).eval ((cC 471).envAt k g st.data) = _ from h30) l (hT _ hb) (hT _ (by omega))
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDC1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have heq : subOf ps (N - deep) (a + 1) = subOf ps (N - deep) ((a + 1) - 1) := by
      have h := ht.1
      change _ = true at h
      rw [t] at h
      simpa using h
    exact .done _ ⟨w, _, to_wholeD hA hc hm (B := cE) hpc (σs := []) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl ((hD.same hW hS hA hc hm
          (.inl hB) (by decide +kernel)).skip hb heq) (by decide +kernel)
        fun h => ⟨h, h28, h29⟩⟩
  · have hne : ¬subOf ps (N - deep) (a + 1) = subOf ps (N - deep) ((a + 1) - 1) := by
      have h := ht.1
      change _ = false at h
      rw [t] at h
      simpa using h
    exact .done _ ⟨w + 1, _, to_wholeD hA hc hm (B := cE) hpc (σs := [(28, .bin .add .W64 (.var 28) (.lit 1))])
      (lim := [(0, 0, 608), (7, 8, 16)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl (hD.push hW hS hA hc hm hB
          (by decide) (by decide +kernel) (v := .var 30)
          (by decide +kernel) hb h30 hne) (by decide +kernel)
        fun h => ⟨h, e28, h29⟩⟩

sym_walk wDC2 := run code jtD cutsD 478 (cC 478).S

/-- The second number of a pair is kept, or not. -/
theorem cC2_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (cC 478) (AtC rt σ0 m0 N start deep maxG nl n ps 478 w a
      (a + 1)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ w, ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cE
      (AtE rt σ0 m0 N start deep maxG nl n ps w a) g st' (rtRel σ0.own)) st := by
  have hc : Std1 (cC 478) = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, ha, hb, h28, h29, h30, hB⟩ := hA.p
  obtain ⟨hw0, hwa, -⟩ := hD.bounds
  have l := hD.last (k := k) hB (by decide)
  have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval ((cC 478).envAt k g st.data) = BitVec.ofNat 64 (w + 1) :=
    add_ev (env := (cC 478).envAt k g st.data) (a := .var 28) (b := .lit 1) (n := 1) h28 rfl
  have t : (SBool.cmp .eq .W64 (.var 30) (.load 7 0 8)).eval ((cC 478).envAt k g st.data) =
      decide (subOf ps (N - deep) (a + 1) = subOf ps (N - deep) ((a + 1) - 1)) :=
    eq_ev (show (Sym.var 30).eval ((cC 478).envAt k g st.data) = _ from h30) l (hT _ hb) (hT _ (by omega))
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDC2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have heq : subOf ps (N - deep) (a + 1) = subOf ps (N - deep) ((a + 1) - 1) := by
      have h := ht.1
      change _ = true at h
      rw [t] at h
      simpa using h
    exact .done _ ⟨w, _, to_wholeD hA hc hm (B := cE) hpc (σs := []) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl ((hD.same hW hS hA hc hm
          (.inl hB) (by decide +kernel)).skip hb heq) (by decide +kernel)
        fun h => ⟨h, h28, h29⟩⟩
  · have hne : ¬subOf ps (N - deep) (a + 1) = subOf ps (N - deep) ((a + 1) - 1) := by
      have h := ht.1
      change _ = false at h
      rw [t] at h
      simpa using h
    exact .done _ ⟨w + 1, _, to_wholeD hA hc hm (B := cE) hpc (σs := [(28, .bin .add .W64 (.var 28) (.lit 1))])
      (lim := [(0, 0, 608), (7, 8, 16)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl (hD.push hW hS hA hc hm hB
          (by decide) (by decide +kernel) (v := .var 30)
          (by decide +kernel) hb h30 hne) (by decide +kernel)
        fun h => ⟨h, e28, h29⟩⟩

sym_walk wDE := run code jtD cutsD 460 cE.S

/-- The end of a pair. -/
theorem cE_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hev : (ps.length - a) % 2 = 0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cE (AtE rt σ0 m0 N start deep maxG nl n ps w a) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Deduped rt σ0 m0 N start deep maxG nl n ps k S st' ∨
      ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cL (AtL rt σ0 m0 N start deep maxG nl n ps w (a + 2)) g st'
        (rtRel σ0.own)) st := by
  have hc : Std1 cE = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, h28, h29⟩ := hA.p
  obtain ⟨hw0, hwa, hac⟩ := hD.bounds
  have e29 : (Sym.bin .add .W64 (.lit 2) (.var 29)).eval (cE.envAt k g st.data) = BitVec.ofNat 64 (a + 2) := by
    rw [add_ev (env := cE.envAt k g st.data) (a := .lit 2) (b := .var 29) (m := 2) rfl h29, Nat.add_comm]
  have t : (SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.lit 2) (.var 29))).eval (cE.envAt k g st.data) =
      decide (ps.length = a + 2) :=
    eq_ev (show (Sym.var 21).eval (cE.envAt k g st.data) = _ from hD.cnt) e29 (by omega) (by omega)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDE ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have heq : ps.length = a + 2 := by
      have h := ht.1
      change _ = true at h
      rw [t] at h
      simpa using h
    exact .done _ (.inl ⟨w, _, to_wholeD hA hc hm (B := cZ) hpc (σs := []) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel)
        fun h => ⟨heq ▸ h, h28⟩⟩)
  · have hne : ¬ps.length = a + 2 := by
      have h := ht.1
      change _ = false at h
      rw [t] at h
      simpa using h
    refine .done _ (.inr ⟨_, to_partD hW hS hA hc hm (B := cL) hpc (σs := [(29, .bin .add .W64 (.lit 2) (.var 29)),
          (33, .bin .add .W64 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 29))
            (.lit 8))) (.lit 0))]) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel) (b := a + 2)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨29, _, rfl, rfl, e29, by dsimp only; omega⟩) ⟨rfl, ?_, by omega⟩ (by decide) rfl
        fun h h' => ⟨h, by omega, h28, e29, h'⟩⟩)
    show g 24 + (Sym.bin .add .W64 (.lit 2) (.var 29)).eval
      (cE.envAt k g st.data) * BitVec.ofNat 64 8 + BitVec.ofNat 64 0 = _
    rw [e29, ← BitVec.ofNat_mul, Nat.mul_comm]
    exact BitVec.add_zero _

/-- **The pairs**, to the end. -/
theorem pairs_run (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S) :
    ∀ r w a, ps.length = a + 2 * r → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cL (AtL rt σ0 m0 N start deep maxG nl n ps w a) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Deduped rt σ0 m0 N start deep maxG nl n ps k S) st
  | 0, w, a, hr, g, st, hA => by
    have := hA.p.2.1
    omega
  | r + 1, w, a, hr, g, st, hA => by
    have back : ∀ w g st, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cE
      (AtE rt σ0 m0 N start deep maxG nl n ps w a) g st (rtRel σ0.own) →
        Eventually (step1 Host.exe) (Deduped rt σ0 m0 N start deep maxG nl n ps k S) st := fun w g st hA =>
      Eventually.bind (cE_step hp hW hS (by omega) hA) fun _ h => h.elim (.done _) fun ⟨g, h⟩ =>
        pairs_run hp hW hS r w (a + 2) (by omega) g _ h
    refine Eventually.bind (cL_step hp hW hS hA) fun _ ⟨g, h⟩ => ?_
    refine Eventually.bind (cC0_step hp hW hS h) fun _ ⟨w, i, hi, g, h⟩ => ?_
    rcases hi with rfl | rfl
    · refine Eventually.bind (cR0_step hp hW hS h) fun _ ⟨g, h⟩ => ?_
      exact Eventually.bind (cC1_step hp hW hS h) fun _ ⟨w, g, h⟩ => back w g _ h
    · refine Eventually.bind (cR1_step hp hW hS h) fun _ ⟨g, h⟩ => ?_
      exact Eventually.bind (cC2_step hp hW hS h) fun _ ⟨w, g, h⟩ => back w g _ h

sym_walk wDH := run code jtD cutsD 341 cH.S

/-- Before the pairs. -/
theorem cH_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    {i : Nat}
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cH (AtH rt σ0 m0 N start deep maxG nl n ps w a i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Deduped rt σ0 m0 N start deep maxG nl n ps k S st' ∨
      ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cL (AtL rt σ0 m0 N start deep maxG nl n ps w a) g st'
        (rtRel σ0.own)) st := by
  have hc : Std1 cH = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, hev, hi, h3, hic, hiff, h28, h29, h31, h32⟩ := hA.p
  obtain ⟨hw0, hwa, hac⟩ := hD.bounds
  have t : (SBool.cmp .eq .W64 (.var 32) (.var 31)).eval (cH.envAt k g st.data) = decide (ps.length - 3 = i - 1) :=
    eq_ev (show (Sym.var 32).eval (cH.envAt k g st.data) = _ from h32)
      (show (Sym.var 31).eval (cH.envAt k g st.data) = _ from h31) (by omega) (by omega)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDH ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have hne : ¬ps.length - 3 = i - 1 := by
      have h := ht.1
      change (!_) = true at h
      rw [t] at h
      simpa using h
    have hne' : a ≠ ps.length := fun h => hne (hiff.mpr h).symm
    exact .done _ (.inr ⟨_, to_partD hW hS hA hc hm (B := cL) hpc (σs := [(33, .bin .add .W64 (.bin .add .W64
      (.var 24) (.bin .mul .W64 (.var 29) (.lit 8))) (.lit 0))]) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel) (b := a)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨29, _, rfl, rfl, h29, by dsimp only; omega⟩) ⟨rfl, part_at rfl h29 (by omega), by omega⟩
              (by decide) rfl
        fun h h' => ⟨h, by omega, h28, h29, h'⟩⟩)
  · have he : ps.length - 3 = i - 1 := by
      have h := ht.1
      change (!_) = false at h
      rw [t] at h
      simpa using h
    have heq : a = ps.length := hiff.mp he.symm
    exact .done _ (.inl ⟨w, _, to_wholeD hA hc hm (B := cZ) hpc (σs := []) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel)
        fun h => ⟨heq ▸ h, h28⟩⟩)

sym_walk wDO := run code jtD cutsD 331 cO.S

/-- One number alone, before the pairs. -/
theorem cO_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    {i : Nat}
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cO (AtO rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ w, ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cH
      (AtH rt σ0 m0 N start deep maxG nl n ps w (i + 2) i) g st' (rtRel σ0.own)) st := by
  have hc : Std1 cO = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, hi, hev, h28, h29, h31, h32, hB⟩ := hA.p
  obtain ⟨hw0, -, -⟩ := hD.bounds
  have l0 := hD.last (k := k) hB (by decide)
  have l16 := hD.num (k := k) hB (t := 2) (by decide) (by omega)
  rw [show i - 1 + 2 = i + 1 by omega] at l16
  have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval (cO.envAt k g st.data) = BitVec.ofNat 64 (i + 1) :=
    add_ev (env := cO.envAt k g st.data) (a := .var 28) (b := .lit 1) (n := 1) h28 rfl
  have e29 : (Sym.bin .add .W64 (.lit 2) (.var 28)).eval (cO.envAt k g st.data) = BitVec.ofNat 64 (i + 2) := by
    rw [add_ev (env := cO.envAt k g st.data) (a := .lit 2) (b := .var 28) (m := 2) rfl h28, Nat.add_comm]
  have t : (SBool.cmp .eq .W64 (.load 7 16 8) (.load 7 0 8)).eval (cO.envAt k g st.data) =
      decide (subOf ps (N - deep) (i + 1) = subOf ps (N - deep) (i + 1 - 1)) :=
    eq_ev l16 l0 (hT _ hi) (hT _ (by omega))
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDO ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have heq : subOf ps (N - deep) (i + 1) = subOf ps (N - deep) (i + 1 - 1) := by
      have h := ht.1
      change _ = true at h
      rw [t] at h
      simpa using h
    exact .done _ ⟨i, _, to_wholeD hA hc hm (B := cH) hpc (σs := [(29, .bin .add .W64 (.lit 2) (.var 28))])
      (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl ((hD.same hW hS hA hc hm
          (.inl hB) (by decide +kernel)).skip hi heq) (by decide +kernel)
        fun h => ⟨h, hev, hw0, by omega, by omega, by omega, h28, e29, h31, h32⟩⟩
  · have hne : ¬subOf ps (N - deep) (i + 1) = subOf ps (N - deep) (i + 1 - 1) := by
      have h := ht.1
      change _ = false at h
      rw [t] at h
      simpa using h
    exact .done _ ⟨i + 1, _, to_wholeD hA hc hm (B := cH) hpc (σs := [(28, .bin .add .W64 (.var 28) (.lit 1)), (29,
      .bin .add .W64 (.lit 2) (.var 28))]) (lim := [(0, 0, 608), (7, 8, 16)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl (hD.push hW hS hA hc hm hB
          (by decide) (by decide +kernel) (v := .load 7 16 8)
          (by decide +kernel) hi l16 hne) (by decide +kernel)
        fun h => ⟨h, hev, hw0, by omega, by omega, by omega, e28, e29, h31, h32⟩⟩

sym_walk wDX := run code jtD cutsD 320 cX.S

/-- The first number that is equal to the one before it. -/
theorem cX_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    {i : Nat}
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cX (AtX rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Deduped rt σ0 m0 N start deep maxG nl n ps k S st' ∨
      (∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cH (AtH rt σ0 m0 N start deep maxG nl n ps i
        (i + 1) i) g st' (rtRel σ0.own)) ∨
      ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cO (AtO rt σ0 m0 N start deep maxG nl n ps i) g st'
        (rtRel σ0.own)) st := by
  have hc : Std1 cX = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, h28, h29⟩ := hA.p
  obtain ⟨hw0, -, hac⟩ := hD.bounds
  have e31 : (Sym.bin .add .W64 (.var 28) (.lit 18446744073709551615)).eval (cX.envAt k g st.data) = BitVec.ofNat 64
    (i - 1) :=
    pred_ev (env := cX.envAt k g st.data) (a := .var 28) (j := 1) h28 hw0 (by decide +kernel)
  have t : (SBool.cmp .ult .W64 (.var 29) (.var 21)).eval (cX.envAt k g st.data) = decide (i + 1 < ps.length) :=
    ult_ev (show (Sym.var 29).eval (cX.envAt k g st.data) = _ from h29)
      (show (Sym.var 21).eval (cX.envAt k g st.data) = _ from hD.cnt) (by omega) (by omega)
  have q := parity_ev (env := cX.envAt k g st.data) (a := .var 21) hD.cnt e31 (by omega)
  have e32 : 3 ≤ ps.length → (Sym.bin .add .W64 (.var 21) (.lit 18446744073709551613)).eval
    (cX.envAt k g st.data) = BitVec.ofNat 64 (ps.length - 3) :=
    fun h3 => pred_ev (env := cX.envAt k g st.data) (a := .var 21) (j := 3) hD.cnt h3 (by decide +kernel)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDX ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have hge : ¬i + 1 < ps.length := by
      have h := ht.1
      change (!_) = true at h
      rw [t] at h
      simpa using h
    have heq : i + 1 = ps.length := by omega
    exact .done _ (.inl ⟨i, _, to_wholeD hA hc hm (B := cZ) hpc (σs := []) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel)
        fun h => ⟨heq ▸ h, h28⟩⟩)
  · have hlt : i + 1 < ps.length := by
      have h := ht.2.1
      change (!_) = false at h
      rw [t] at h
      simpa using h
    have hq : (ps.length - (i - 1)) % 2 = 0 := by
      have h := ht.1
      change _ = true at h
      rw [q] at h
      simpa using h
    exact .done _ (.inr (.inl ⟨_, to_wholeD hA hc hm (B := cH) hpc (σs := [(31, .bin .add .W64 (.var 28)
      (.lit 18446744073709551615)),
          (32, .bin .add .W64 (.var 21) (.lit 18446744073709551613))]) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel)
        fun h => ⟨h, by omega, hw0, by omega, by omega, by omega, h28, h29, e31, e32 (by omega)⟩⟩))
  · have hlt : i + 1 < ps.length := by
      have h := ht.2.1
      change (!_) = false at h
      rw [t] at h
      simpa using h
    have hq : ¬(ps.length - (i - 1)) % 2 = 0 := by
      have h := ht.1
      change _ = false at h
      rw [q] at h
      simpa using h
    exact .done _ (.inr (.inr ⟨_, to_partD hW hS hA hc hm (B := cO) hpc (σs := [(31, .bin .add .W64 (.var 28)
      (.lit 18446744073709551615)),
          (32, .bin .add .W64 (.var 21) (.lit 18446744073709551613)),
          (33, .bin .add .W64 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 28) (.lit 8)))
            (.lit 18446744073709551608))]) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel) (b := i - 1)
        (by intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨29, _, rfl, rfl, h29, (show ((8 * (i + 1) : Nat) : Int) = (8 * (i - 1) : Nat) + 16 by omega)⟩
            · obtain rfl := List.mem_singleton.mp hq
              exact ⟨28, _, rfl, rfl, h28, (show ((8 * i : Nat) : Int) = (8 * (i - 1) : Nat) + 8 by omega)⟩) ⟨rfl,
                part_before rfl h28 hw0, by omega⟩ (by decide) rfl
        fun h h' => ⟨h, hlt, by omega, h28, h29, e31, e32 (by omega), h'⟩⟩))

sym_walk wDF := run code jtD cutsD 310 cF.S

/-- A turn of the scan. -/
theorem cF_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    {i : Nat}
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cF (AtF rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Deduped rt σ0 m0 N start deep maxG nl n ps k S st' ∨
      (∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cX (AtX rt σ0 m0 N start deep maxG nl n ps i) g st'
        (rtRel σ0.own)) ∨
      (i + 1 < ps.length ∧ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cF
        (AtF rt σ0 m0 N start deep maxG nl n ps (i + 1)) g st' (rtRel σ0.own))) st := by
  have hc : Std1 cF = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  obtain ⟨hD, hi, h28, hB⟩ := hA.p
  obtain ⟨hw0, -, hac⟩ := hD.bounds
  have l0 := hD.last (k := k) hB (by decide)
  have l8 := hD.num (k := k) hB (t := 1) (by decide) (by omega)
  rw [show i - 1 + 1 = i by omega] at l8
  have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval (cF.envAt k g st.data) = BitVec.ofNat 64 (i + 1) :=
    add_ev (env := cF.envAt k g st.data) (a := .var 28) (b := .lit 1) (n := 1) h28 rfl
  have t : (SBool.cmp .eq .W64 (.load 7 8 8) (.load 7 0 8)).eval (cF.envAt k g st.data) = decide (subOf ps
    (N - deep) i = subOf ps (N - deep) (i - 1)) :=
    eq_ev l8 l0 (hT _ hi) (hT _ (by omega))
  have q : (SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (cF.envAt k g st.data) =
      decide (ps.length = i + 1) :=
    eq_ev (show (Sym.var 21).eval (cF.envAt k g st.data) = _ from hD.cnt) e28 (by omega) (by omega)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDF ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have heq : subOf ps (N - deep) i = subOf ps (N - deep) (i - 1) := by
      have h := ht.1
      change _ = true at h
      rw [t] at h
      simpa using h
    exact .done _ (.inr (.inl ⟨_, to_wholeD hA hc hm (B := cX) hpc (σs := [(29, .bin .add .W64 (.var 28) (.lit 1))])
      (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl ((hD.same hW hS hA hc hm
          (.inl hB) (by decide +kernel)).skip hi heq) (by decide +kernel)
        fun h => ⟨h, h28, e28⟩⟩))
  · have hne : ¬subOf ps (N - deep) i = subOf ps (N - deep) (i - 1) := by
      have h := ht.2.1
      change _ = false at h
      rw [t] at h
      simpa using h
    have hl : ¬ps.length = i + 1 := by
      have h := ht.1
      change (!_) = true at h
      rw [q] at h
      simpa using h
    exact .done _ (.inr (.inr ⟨by omega, _, to_partD hW hS hA hc hm (B := cF) hpc (σs := [(28, .bin .add .W64
      (.var 28) (.lit 1)), (33, .bin .add .W64 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 28) (.lit 8)))
      (.lit 0))]) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl ((hD.same hW hS hA hc hm (.inl hB)
          (by decide +kernel)).scan hi hne) (by decide +kernel) (b := i + 1 - 1)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨28, _, rfl, rfl, e28, by dsimp only; omega⟩) ⟨rfl, part_at rfl h28 (by omega), by omega⟩
              (by decide) rfl
        fun h h' => ⟨h, by omega, e28, h'⟩⟩))
  · have hne : ¬subOf ps (N - deep) i = subOf ps (N - deep) (i - 1) := by
      have h := ht.2.1
      change _ = false at h
      rw [t] at h
      simpa using h
    have hl : ps.length = i + 1 := by
      have h := ht.1
      change (!_) = false at h
      rw [q] at h
      simpa using h
    have hz := (hD.same hW hS hA hc hm (.inl hB) (by decide +kernel)).scan hi hne
    rw [← hl] at hz
    exact .done _ (.inl ⟨ps.length, _, to_wholeD hA hc hm (B := cZ) hpc (σs := [(28, .var 21)]) (lim := [(0, 0,
      608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl hz (by decide +kernel)
        fun h => ⟨h, hD.cnt⟩⟩)

/-- **From the first number that is equal to the one before it**, to the end. -/
theorem shift_run (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    {i : Nat}
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cX (AtX rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Deduped rt σ0 m0 N start deep maxG nl n ps k S) st := by
  have hH : ∀ w a g st, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cH
    (AtH rt σ0 m0 N start deep maxG nl n ps w a i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Deduped rt σ0 m0 N start deep maxG nl n ps k S) st := fun w a g st hA =>
    Eventually.bind (cH_step hp hW hS hA) fun _ h => h.elim (.done _) fun ⟨g, h⟩ => by
      have h1 := h.p.2.1
      have h2 := hA.p.2.1
      exact pairs_run hp hW hS ((ps.length - a) / 2) w a (by omega) g _ h
  refine Eventually.bind (cX_step hp hW hS hA) fun _ h => ?_
  rcases h with h | ⟨g, h⟩ | ⟨g, h⟩
  · exact .done _ h
  · exact hH _ _ g _ h
  · exact Eventually.bind (cO_step hp hW hS h) fun _ ⟨w, g, h⟩ => hH _ _ g _ h

/-- **The scan**, to the end. -/
theorem scan_run (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S) :
    ∀ r i, ps.length = i + r + 1 → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cF (AtF rt σ0 m0 N start deep maxG nl n ps i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Deduped rt σ0 m0 N start deep maxG nl n ps k S) st
  | r, i, hr, g, st, hA => by
    refine Eventually.bind (cF_step hp hW hS hA) fun _ h => ?_
    rcases h with h | ⟨g, h⟩ | ⟨hi, g, h⟩
    · exact .done _ h
    · exact shift_run hp hW hS h
    · match r, hr with
      | 0, hr => omega
      | r + 1, hr => exact scan_run hp hW hS r (i + 1) (by omega) g _ h

sym_walk wD3 := run code jtD cutsD 303 (sd 303).S

/-- The start, with one position or more. -/
theorem sd3_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (sd 303)
      (CapS rt σ0 m0 N start deep maxG nl n ps ps.length) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Deduped rt σ0 m0 N start deep maxG nl n ps k S st' ∨
      (1 < ps.length ∧ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cF
        (AtF rt σ0 m0 N start deep maxG nl n ps 1) g st' (rtRel σ0.own))) st := by
  have hc : Std1 (sd 303) = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  have hcnt := hW.toArmPre.ps0
  obtain ⟨hdf, f, hpl⟩ := hA.p
  have hD : CapD rt σ0 m0 N start deep maxG nl n ps 1 1 g st.data := ⟨hdf, f, _, Kept.one (by omega), .of_places hpl⟩
  have t : (SBool.cmp .eq .W64 (.var 21) (.lit 1)).eval ((sd 303).envAt k g st.data) = decide (ps.length = 1) :=
    eq_ev (show (Sym.var 21).eval ((sd 303).envAt k g st.data) = _ from hD.cnt) rfl (by omega) (by decide)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wD3 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have h1 : ps.length = 1 := by
      have h := ht.1
      change _ = true at h
      rw [t] at h
      simpa using h
    have heq := h1.symm
    exact .done _ (.inl ⟨1, _, to_wholeD hA hc hm (B := cZ) hpc (σs := [(28, .lit 1)]) (lim := [(0, 0, 608)])
      (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel)
        fun h => ⟨heq ▸ h, rfl⟩⟩)
  · have hne : ¬ps.length = 1 := by
      have h := ht.1
      change _ = false at h
      rw [t] at h
      simpa using h
    exact .done _ (.inr ⟨by omega, _, to_partD hW hS hA hc hm (B := cF) hpc (σs := [(28, .lit 1), (33, .bin .add .W64
      (.var 24) (.lit 0))]) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel) (b := 1 - 1)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨28, _, rfl, rfl, rfl, by dsimp only; omega⟩) ⟨rfl, rfl, by omega⟩ (by decide) rfl
        fun h h' => ⟨h, by omega, rfl, h'⟩⟩)

sym_walk wD7 := run code jtD cutsD 307 (sd 307).S

/-- The start, with two positions or more. -/
theorem sd7_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (h2 : 2 ≤ ps.length)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (sd 307)
      (CapS rt σ0 m0 N start deep maxG nl n ps ps.length) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cF
      (AtF rt σ0 m0 N start deep maxG nl n ps 1) g st' (rtRel σ0.own)) st := by
  have hc : Std1 (sd 307) = true := by decide +kernel
  have hcl := hW.toArmPre.cnt_lt
  have hT := sub_lt hW
  have hcnt := hW.toArmPre.ps0
  obtain ⟨hdf, f, hpl⟩ := hA.p
  have hD : CapD rt σ0 m0 N start deep maxG nl n ps 1 1 g st.data := ⟨hdf, f, _, Kept.one (by omega), .of_places hpl⟩
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wD7 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · exact .done _ ⟨_, to_partD hW hS hA hc hm (B := cF) hpc (σs := [(28, .lit 1), (33, .bin .add .W64 (.var 24)
      (.lit 0))]) (lim := [(0, 0, 608)]) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl (hD.same hW hS hA hc hm (b := 0)
          (z := 0) (.inr rfl) (by decide +kernel)) (by decide +kernel) (b := 1 - 1)
        (by intro q hq
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨28, _, rfl, rfl, rfl, by dsimp only; omega⟩) ⟨rfl, rfl, by omega⟩ (by decide) rfl
        fun h h' => ⟨h, by omega, rfl, h'⟩⟩

/-- **`dedup`**: from the numbers of the sub-blocks to the numbers without repeats. -/
theorem dedup_run (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (h : FilledS k rt S σ0 m0 N start deep maxG nl n ps st) :
    Eventually (step1 Host.exe) (Deduped rt σ0 m0 N start deep maxG nl n ps k S) st := by
  obtain ⟨i, rfl | ⟨rfl, h2⟩, g, h⟩ := h
  · refine Eventually.bind (sd3_step hp hW hS h) fun _ h => h.elim (.done _) fun ⟨h1, g, h⟩ => ?_
    exact scan_run hp hW hS (ps.length - 2) 1 (by omega) g _ h
  · refine Eventually.bind (sd7_step hp hW hS h2 h) fun _ ⟨g, h⟩ => ?_
    exact scan_run hp hW hS (ps.length - 2) 1 (by omega) g _ h

#guard_axioms dedup_run

end

end

end

end ProverAsm.Commit.X64.Rows
