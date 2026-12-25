module

public import ProverX64V3Clmul.Ntt.Gathered.RlCall
public import ProverX64V3Clmul.Ntt.Gathered.Site

/-!
# `GatheredPass::run`'s task closure: the facts at the passes' cuts

- The facts at the cuts between the loops' inner segments (`Iface`): `P166` to `P610` of the unstaged passes, `P935` to
  `P1178` of the staged one, `P1516` at the end (`DEnd`: every cell of the claim's tasks done).
- The cells done, from one step to the next (`DU_start`, `DU_next`, `DU_end`, `DS_…`), on the window's rows.
- The pass's words the code loads (`Lds`), the drains' checks (`Ok.chk0`), the jump table's target (`jt_target`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt

set_option Elab.async false

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

@[expose] public section

namespace GCtx

variable (x : GCtx)

/-- **The cells of the claim's tasks**: a task the residue of a row, or its eighth when staged. -/
def DEnd (p _ : Nat) : Prop :=
  if x.src.staged then x.c.start ≤ p % x.gp.step / 8 ∧ p % x.gp.step / 8 < x.c.stop
  else x.c.start ≤ p % x.gp.step ∧ p % x.gp.step < x.c.stop

section
variable [Kraken.Labels]

/-- **The passes done.** -/
def P1516 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ g 34 = w64 (if x.stream then 1 else 0) ∧ ∃ l, x.RunB x.DEnd l d

/-- A task's head: no block of it done. -/
def P166 (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtU t l g ∧ x.RunB (x.DU t x.hiB) l d

/-- A task done. -/
def P160 (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtU t l g ∧ x.RunB (x.DU t x.gp.firstBlock) l d

/-- The replicas' arm. -/
def P178 (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtU t l g ∧ x.src = .replicas ∧ x.RunB (x.DU t x.hiB) l d

/-- The in-place arm. -/
def P461 (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtU t l g ∧ x.src = .inPlace ∧ x.RunB (x.DU t x.hiB) l d ∧ g 45 = w64 x.n ∧ g 46 = w64 x.gp.firstRow ∧
    g 49 = w64 (x.gp.firstBlock * x.gp.B)

/-- A block's head of the replicas. -/
def P196 (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtB t b l g ∧ x.src = .replicas ∧ g 43 = w64 (b + 1) ∧ x.RunB (x.DU t (b + 1)) l d

/-- A block's head in place. -/
def P528 (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtB t b l g ∧ x.src = .inPlace ∧ g 43 = w64 (b + 1) ∧ x.RunB (x.DU t (b + 1)) l d ∧
    x.GrpU x.G0 x.gp.firstBlock t (g 32) d.dmem

/-- **A transformed group** of residue `t` of block `b`, in the buffer `a`, before its drain: the words a drain's
address is computed from. -/
def DoneU (inp : Bool) (t b : Nat) (l : BitVec 64 × Nat) (a : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  x.AtB t b l g ∧ (if inp then x.src = .inPlace ∧ x.StgU t b g d.dmem else x.src = .replicas) ∧ g 43 = w64 b ∧
    x.RunB (x.DU t (b + 1)) l d ∧ x.GrpU x.LG b t a d.dmem ∧ g 53 = x.w ∧ g 47 = w64 x.n ∧ g 54 = w64 x.gp.step ∧
    g 44 = w64 x.gp.B ∧ g 45 = w64 x.n ∧ g 46 = w64 x.gp.firstRow

def P281 (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.DoneU false t b l (g 33) g d

/-- The group's first word in the window. -/
def wordU (t b : Nat) : Nat := (t + x.gp.B * b - x.gp.firstRow) * x.n

def P565 (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.DoneU true t x.gp.firstBlock l (g 32) g d ∧ g 55 = w64 (x.wordU t x.gp.firstBlock)
def P610 (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.gp.firstBlock < b ∧ x.DoneU true t b l (g 33) g d ∧ g 55 = w64 (x.wordU t b)

/-! The staged pass. -/

/-- The staged pass's constants. -/
def StgG (l : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop :=
  x.Gh g ∧ x.Gv l g ∧ x.Chk g ∧ x.src.staged = true ∧ g 71 = w64 (x.n / 8)

/-- An octet's head: the octets before done. -/
def P941 (o : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.StgG l g ∧ o < x.n / 8 ∧ g 70 = w64 o ∧ g 72 = w64 (64 * o) ∧ x.RunB (x.DS o x.c.start x.hiB) l d

/-- An octet done. -/
def P935 (o : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtO o l g ∧ x.RunB (x.DS (o + 1) x.c.start x.hiB) l d

/-- A staged task's head. -/
def P956 (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtO o l g ∧ x.c.start ≤ q ∧ q < x.c.stop ∧ g 74 = w64 q ∧ x.RunB (x.DS o q x.hiB) l d

/-- A staged task done. -/
def P951 (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtT o q l g ∧ x.RunB (x.DS o q x.gp.firstBlock) l d

/-- The stage filled. -/
def P967 (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtT o q l g ∧ x.RunB (x.DS o q x.hiB) l d ∧ x.GrpS x.G0 x.gp.firstBlock q o (g 32) d.dmem

/-- A staged block's head. -/
def P982 (o q b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtC o q b l g ∧ g 43 = w64 (b + 1) ∧ x.RunB (x.DS o q (b + 1)) l d ∧
    x.GrpS x.G0 x.gp.firstBlock q o (g 32) d.dmem

/-- The group's first word in the window, the octet's lanes. -/
def wordS (o q b : Nat) : Nat := 8 * o + (8 * q + x.gp.B * b - x.gp.firstRow) * x.n

/-- **A transformed group** of octet `o` and task `q` of block `b`, in the buffer `a`, before its drain. -/
def DoneS (o q b : Nat) (l : BitVec 64 × Nat) (a : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtC o q b l g ∧ x.StgS o q b g d.dmem ∧ g 43 = w64 b ∧ x.RunB (x.DS o q (b + 1)) l d ∧
    x.GrpS x.LG b q o a d.dmem ∧ g 53 = x.w ∧ g 47 = w64 x.n ∧ g 54 = w64 x.gp.step ∧
    g 44 = w64 x.gp.B ∧ g 45 = w64 x.n ∧ g 46 = w64 x.gp.firstRow ∧ g 55 = w64 (x.wordS o q b)

def P1178 (o q b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.gp.firstBlock < b ∧ x.DoneS o q b l (g 33) g d

/-- **The words the code loads.** -/
structure Lds (env : Env) : Prop where
  l80 : env.load 4 80 8 = w64 x.gp.layer
  l88 : env.load 4 88 8 = w64 x.gp.g
  l96 : env.load 4 96 8 = w64 x.n
  l104 : env.load 4 104 8 = w64 x.gp.firstBlock
  l112 : env.load 4 112 8 = w64 x.gp.firstBlock
  l120 : env.load 4 120 8 = w64 x.hiB
  l128 : env.load 4 128 8 = w64 x.gp.B
  l136 : env.load 4 136 8 = w64 x.gp.step
  l144 : env.load 4 144 8 = w64 x.width
  l152 : env.load 4 152 8 = w64 (if x.src.staged then 8 else 1)
  B64 : x.gp.B < 2 ^ 64
  s64 : x.gp.step < 2 ^ 64

end

end GCtx

end

public section

theorem gOf_lt [Kraken.Labels] {σ : List (Nat × Sym)} {n : Nat} (h : σ.all (fun q ↦ decide (n ≤ q.1)) = true)
    {env : Env}
    {i : Nat} (hi : i < n) : gOf σ env i = env.vars i := by
  refine gOf_none ?_
  rw [List.lookup_eq_none_iff]
  intro q hq
  have := of_decide_eq_true (List.all_eq_true.mp h q hq)
  have hne : i ≠ q.1 := by omega
  simpa using hne

namespace GCtx

variable {x : GCtx}

/-! ## The constants under other ghosts -/

theorem Gv.congr {l : BitVec 64 × Nat} {g g' : Nat → BitVec 64} (h : x.Gv l g) (he : ∀ i < 35, g' i = g i) :
    x.Gv l g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by rwa [he _ (by decide)], by rwa [he _ (by decide)], by rwa [he _ (by decide)], by rwa [he _ (by decide)],
    by rwa [he _ (by decide)], by rwa [he _ (by decide)]⟩

theorem Chk.congr {g g' : Nat → BitVec 64} (h : x.Chk g) (he : ∀ i < 39, g' i = g i) : x.Chk g' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun hs ↦ by rw [he _ (by decide), he _ (by decide)]; exact h1 hs, by rwa [he _ (by decide)],
    by rwa [he _ (by decide)]⟩

section
variable [Kraken.Labels]

theorem AtU.congr {t : Nat} {l : BitVec 64 × Nat} {g g' : Nat → BitVec 64} (h : x.AtU t l g)
    (he : ∀ i < 41, g' i = g i) : x.AtU t l g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.congr fun i hi ↦ he i (by omega), h2.congr fun i hi ↦ he i (by omega), h3.congr fun i hi ↦ he i (by omega),
    h4, h5, h6, by rwa [he _ (by decide)]⟩

theorem AtB.congr {t b : Nat} {l : BitVec 64 × Nat} {g g' : Nat → BitVec 64} (h : x.AtB t b l g)
    (he : ∀ i < 43, g' i = g i) : x.AtB t b l g' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1.congr fun i hi ↦ he i (by omega), h2, h3, by rwa [he _ (by decide)], by rwa [he _ (by decide)]⟩

end

/-! ## The cells -/

section
variable [Host] (hx : x.Ok)
include hx

/-- A row of the window is of a block it holds. -/
theorem Ok.blk_of_row {i : Nat} (hi : i < x.gp.held) :
    x.gp.firstBlock ≤ (x.gp.firstRow + i) / x.gp.B ∧ (x.gp.firstRow + i) / x.gp.B < x.hiB := by
  have hB := B_pos (x := x)
  have e1 := hx.first_eq; have e2 := hx.held_eq
  constructor
  · rw [Nat.le_div_iff_mul_le hB]; omega
  · rw [Nat.div_lt_iff_lt_mul hB]; unfold GArgs.hiB; rw [Nat.add_mul]; omega

/-- Nothing done is the first task's head. -/
theorem Ok.DU_start {l : BitVec 64 × Nat} {d : MachineData} (h : x.RunB D0 l d) :
    x.RunB (x.DU x.c.start x.hiB) l d := by
  obtain ⟨len, h, hl⟩ := h
  refine ⟨len, h.congr fun i hi l _ ↦ ⟨fun h ↦ h.elim, fun h ↦ ?_⟩, hl⟩
  have := hx.blk_of_row hi
  unfold DU at h
  omega

/-- A task done is the next one's head. -/
theorem Ok.DU_next {t : Nat} {l : BitVec 64 × Nat} {d : MachineData} (h : x.RunB (x.DU t x.gp.firstBlock) l d) :
    x.RunB (x.DU (t + 1) x.hiB) l d := by
  obtain ⟨len, h, hl⟩ := h
  refine ⟨len, h.congr fun i hi l _ ↦ ?_, hl⟩
  have := hx.blk_of_row hi
  unfold DU
  omega

/-- The last task done is the claim done. -/
theorem Ok.DU_end {t : Nat} {l : BitVec 64 × Nat} {d : MachineData} (hu : x.src.staged = false) (ht : t + 1 = x.c.stop)
    (h : x.RunB (x.DU t x.gp.firstBlock) l d) : x.RunB x.DEnd l d := by
  obtain ⟨len, h, hl⟩ := h
  refine ⟨len, h.congr fun i hi l _ ↦ ?_, hl⟩
  have := hx.blk_of_row hi
  unfold DU DEnd
  rw [hu]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- Nothing done is the first octet's head. -/
theorem Ok.DS_start {l : BitVec 64 × Nat} {d : MachineData} (h : x.RunB D0 l d) :
    x.RunB (x.DS 0 x.c.start x.hiB) l d := by
  obtain ⟨len, h, hl⟩ := h
  refine ⟨len, h.congr fun i hi l _ ↦ ⟨fun h ↦ h.elim, fun h ↦ ?_⟩, hl⟩
  have := hx.blk_of_row hi
  unfold DS at h
  omega

/-- A task of an octet done is the next one's head. -/
theorem Ok.DS_task {o q : Nat} {l : BitVec 64 × Nat} {d : MachineData} (h : x.RunB (x.DS o q x.gp.firstBlock) l d) :
    x.RunB (x.DS o (q + 1) x.hiB) l d := by
  obtain ⟨len, h, hl⟩ := h
  refine ⟨len, h.congr fun i hi l _ ↦ ?_, hl⟩
  have := hx.blk_of_row hi
  unfold DS
  omega

/-- The last task of an octet done is the next octet's head. -/
theorem Ok.DS_octet {o q : Nat} {l : BitVec 64 × Nat} {d : MachineData} (hq : q + 1 = x.c.stop)
    (h : x.RunB (x.DS o q x.gp.firstBlock) l d) : x.RunB (x.DS (o + 1) x.c.start x.hiB) l d := by
  obtain ⟨len, h, hl⟩ := h
  refine ⟨len, h.congr fun i hi l _ ↦ ?_, hl⟩
  have := hx.blk_of_row hi
  unfold DS
  omega

/-- The last octet done is the claim done. -/
theorem Ok.DS_end {o : Nat} {l : BitVec 64 × Nat} {d : MachineData} (hu : x.src.staged = true) (ho : o + 1 = x.n / 8)
    (h : x.RunB (x.DS (o + 1) x.c.start x.hiB) l d) : x.RunB x.DEnd l d := by
  obtain ⟨len, h, hl⟩ := h
  refine ⟨len, h.congr fun i hi l' hl' ↦ ?_, hl⟩
  have := hx.blk_of_row hi
  have h8 := (hx.two_n hu).1
  unfold DS DEnd
  rw [hu]
  simp only [↓reduceIte]
  omega

/-! ## The loads -/

omit hx in
/-- **The words the code loads**, from the claim. -/
theorem lds {env : Env} (L : x.Ld env) : x.Lds env :=
  ⟨L.pass (80, _) (List.mem_of_getElem? (i := 4) rfl), L.pass (88, _) (List.mem_of_getElem? (i := 5) rfl),
    L.pass (96, x.n) (List.mem_of_getElem? (i := 6) rfl), L.pass (104, _) (List.mem_of_getElem? (i := 7) rfl),
    L.pass (112, _) (List.mem_of_getElem? (i := 8) rfl), L.pass (120, x.hiB) (List.mem_of_getElem? (i := 9) rfl),
    L.pass (128, _) (List.mem_of_getElem? (i := 10) rfl), L.pass (136, _) (List.mem_of_getElem? (i := 11) rfl),
    L.pass (144, x.width) (List.mem_of_getElem? (i := 12) rfl),
    L.pass (152, if x.src.staged then 8 else 1) (List.mem_of_getElem? (i := 13) rfl),
    L.words (128, x.gp.B) (List.mem_of_getElem? (i := 10) rfl),
    L.words (136, x.gp.step) (List.mem_of_getElem? (i := 11) rfl)⟩

omit [Host] hx in
/-- The low bits `7` of a length of whole lines and the bits `56` of a line's address are zero. -/
theorem al_zero {n : Nat} {a : BitVec 64} (hn : 8 ∣ n) (ha : a.toNat % 64 = 0) :
    BinOp.apply .or .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (w64 n)) (w64 7))
      (BinOp.apply .and .W32 a (w64 56)) =
      0 := by
  have h1 : (low .W32 a) &&& (low .W32 (w64 56)) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (low .W32 (w64 56)).toNat = 63 &&& 56 from rfl, ← Nat.and_assoc,
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have : (low .W32 a).toNat % 2 ^ 6 = 0 := by
      show (a.setWidth 32).toNat % 64 = 0
      rw [BitVec.toNat_setWidth]
      omega
    rw [this]
    rfl
  have h2 : (low .W32 (UnOp.apply .trunc .W32 (w64 n))) &&& (low .W32 (w64 7)) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (low .W32 (w64 7)).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    show n % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 % 2 ^ 3 = 0
    omega
  simp only [BinOp.apply] at h1 h2 ⊢
  rw [h1, h2]
  decide

omit hx in
/-- **The jump table's target**: the arm of the source's tag. -/
theorem jt_target (helf : GatheredJtElf) {env : Env} (hb : env.base 8 = addrOf ".LJTI627_0") (hI : x.Inv env.mem0)
    (L : x.Ld env) : (Sym.bin .add .W64 (.label ".LJTI627_0") (.un (.sext .W32) .W64
      (.loadx 8 0 (.bin .mul .W64 (.load 4 0 8) (.lit 4)) 4))).eval env =
      (Kraken.label! (gatheredArms.getD x.src.tag "")).toBitVec := by
  have hj : x.src.tag < 4 := by cases x.src <;> simp [GSrc.tag]
  have l0 : env.load 4 0 8 = w64 x.src.tag := L.pass (0, _) (List.mem_of_getElem? (i := 0) rfl)
  have hbytes : BytesAt env.mem0 (addrOf gatheredJt.1) gatheredJt.2 :=
    hI.2.2.1 gatheredJt (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hidx : ((Sym.bin .mul .W64 (.load 4 0 8) (.lit 4)).eval env).toNat = 4 * x.src.tag := by
    show (BinOp.apply .mul .W64 (env.load 4 0 8) (w64 4)).toNat = _
    rw [l0, mul_n, toNat_n (by omega), Nat.mul_comm]
  have hv := (gatheredJtOff x.src.tag).isLt
  have hword : WordAt env.mem0 (addrOf ".LJTI627_0" + w64 (4 * x.src.tag)) 4 (gatheredJtOff x.src.tag).toNat := by
    refine ProverAsm.Runtime.wordAt_of_digits (by simpa using hv) fun i hi ↦ ?_
    have := hbytes (4 * x.src.tag + i) (by simp [gatheredJt, gatheredArms]; omega)
    rw [NativeRustcX64.Sym.addr_add]
    refine Eq.trans this ?_
    simp only [gatheredJt, List.getElem_map, List.getElem_range, Option.some.injEq]
    rw [show (4 * x.src.tag + i) / 4 = x.src.tag by omega, show (4 * x.src.tag + i) % 4 = i by omega]
    apply UInt8.toNat.inj
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  have hload : (Sym.loadx 8 0 (.bin .mul .W64 (.load 4 0 8) (.lit 4)) 4).eval env =
      w64 (gatheredJtOff x.src.tag).toNat := by
    show env.load 8 (0 + _) 4 = _
    rw [hidx, Nat.zero_add, ProverX64V3Clmul.Pool.load_eq_wordOf, hb, ← hword.2]
  show BinOp.apply .add .W64 (Kraken.Labels.label! ".LJTI627_0").toBitVec (UnOp.apply (.sext .W32) .W64 _) = _
  rw [hload]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  have hsx : ((w64 (gatheredJtOff x.src.tag).toNat).setWidth 32).signExtend 64 =
      (gatheredJtOff x.src.tag).signExtend 64 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [BitVec.setWidth_eq, hsx]
  exact helf x.src.tag (by simpa [gatheredArms] using hj)

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
