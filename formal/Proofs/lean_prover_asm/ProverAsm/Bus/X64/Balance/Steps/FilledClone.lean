module

public import ProverAsm.Bus.X64.Balance.Steps.FilledBlock
public import ProverAsm.Bus.X64.Balance.Steps.Free

/-!
# `prove_balance`'s groups: `group[j + 1]` cloned onto `filled`

When window `j`'s delta has no fewer terms than `group[j + 1]` (2169), `filled`'s next block is a clone of
`group[j + 1]` (`nextOf`). The clone's terms are copied (2204 to 2212: `__rust_alloc(48 n, 8)`, a null result a
stop, `memcpy`), or are none (`n = 0`, straight to 2217). The clone is written into `filled`'s slot `j + 1`
(2224 to 2227), after `grow_one(&filled)` when `filled` is full (2223). The delta's terms are then freed (2242),
unless the delta has no buffer.

- `CloneC`: window `j`'s context, the clone's fields in the frame (`CloneF`).
- `e2169_2204`, `e2169_2217`: the clone's fields read.
- `e2204_2205`, `e2205_2211`, `e2211_2212`, `e2212_2217`: the terms copied (`TermsCopy`, as `DeltaT`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)
open ProverAsm.Contract.Bus.BalanceCallees (LeafBlockGrowOneSpec leafBlockGrowOneLabel)
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-! ## The facts -/

/-- **The clone's fields in the frame**: its side, offset, kappa and rows (1008 to 1011), its constant's first two
limbs (1004, 1005). -/
def CloneF (g : Nat → BitVec 64) (b : LeafBlock) : Prop :=
  (g 1008).toNat = b.side ∧ (g 1009).toNat = b.offset ∧ (g 1010).toNat = b.kappa ∧ (g 1011).toNat = b.rows ∧
    g 1004 = BitVec.ofNat 64 (limbW b.constPart 0) ∧ g 1005 = BitVec.ofNat 64 (limbW b.constPart 1)

/-- **The clone's context**: window `j`'s (`WinC` but `group[j]`'s address), `filled`'s next block `group[j + 1]`,
its fields in the frame (`CloneF`), `group[j + 1]`'s slot at `104(%rsp)` (1013). -/
def CloneC (bks : List LeafBlock) (L1 Lf : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List (List LeafBlock)) (p : BitVec 64) (ks : List (Nat × Nat)) (cap : Nat)
    (xs : List Nat) (bs : List LeafBlock) (tq : Nat → BitVec 64) (j : Nat) : Prop :=
  GS' bks L1 g d w i Ln ns p ks cap xs bs tq ∧ g 1012 = BitVec.ofNat 64 cap ∧
    FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 1)) ∧ g 1262 = BitVec.ofNat 64 (j + 1) ∧
    j + 1 < bs.length ∧ g 1076 = BitVec.ofNat 64 (bs.length - j) ∧ g 1013 = off (g 1020) (8 * (j + 1)) ∧
    nextOf bs j = bs.getD (j + 1) default ∧ CloneF g (bs.getD (j + 1) default)

/-- The ghosts `CloneC` reads. -/
def cloneCG : List Nat := gsG' ++ [1004, 1005, 1008, 1009, 1010, 1011, 1012, 1013, 1076, 1260, 1261, 1262]

/-- `CloneC` where its blocks' bytes are kept, the ghosts it reads as they were. -/
theorem CloneC.keep {L1 Lf : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j : Nat}
    (h : CloneC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j) (hg : ∀ q ∈ cloneCG, g' q = g q)
    (hnw : ∀ x ∈ Lf, NoWrap x.1 x.2) (h1 : ∀ q, InBlk L1 q → d'.dmem.get? q = d.dmem.get? q)
    (hf : ∀ q, InBlk Lf q → d'.dmem.get? q = d.dmem.get? q) : CloneC bks L1 Lf g' d' w i Ln ns p ks cap xs bs tq j := by
  obtain ⟨hG, h12, hF, h62, hj, h76, h13, hn, f8, f9, f10, f11, f4, f5⟩ := h
  have e : ∀ q ∈ ([1004, 1005, 1008, 1009, 1010, 1011, 1012, 1013, 1076, 1260, 1261, 1262] : List Nat),
      g' q = g q := fun q hq => hg q (List.mem_append_right _ hq)
  refine ⟨hG.keep (fun q hq => hg q (List.mem_append_left _ hq)) h1, (e 1012 (by simp)).trans h12, ?_,
    (e 1262 (by simp)).trans h62, hj, (e 1076 (by simp)).trans h76,
    by rw [e 1013 (by simp), hg 1020 (by simp [cloneCG, gsG']), h13], hn,
    by rw [e 1008 (by simp)]; exact f8, by rw [e 1009 (by simp)]; exact f9, by rw [e 1010 (by simp)]; exact f10,
    by rw [e 1011 (by simp)]; exact f11, (e 1004 (by simp)).trans f4, (e 1005 (by simp)).trans f5⟩
  rw [e 1261 (by simp), e 1260 (by simp)]
  exact hF.keep hnw hf

/-- **The clone's terms' copy, `__rust_alloc(48 n, 8)`** (2204): the clone's context; the delta's terms (buffer in
RBX (31), capacity at `24(%rsp)` (1002)); the alignment in RSI (32), the size in RDI (33) and R12 (35);
`group[j + 1]`'s address in RBP (34), its terms' buffer in R13 (36), their count `n` in R15 (37), not zero; the last
limb at `16(%rsp)` (1001). -/
def Q2204 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧ CloneC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g 1002).toNat (deltaOf bs j).terms ∧ 0 < (bs.getD (j + 1) default).terms.size ∧
    g 32 = BitVec.ofNat 64 8 ∧
    g 33 = BitVec.ofNat 64 (48 * (bs.getD (j + 1) default).terms.size) ∧ g 34 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧
    g 35 = BitVec.ofNat 64 (48 * (bs.getD (j + 1) default).terms.size) ∧ g 36 = tq (j + 1) ∧
    g 37 = BitVec.ofNat 64 (bs.getD (j + 1) default).terms.size ∧
    g 1001 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 2)

/-- **After it** (2205): its result in RAX (31), the newest block unless null, 8-aligned; the delta's terms' buffer
in RBX (32); `group[j + 1]`'s address in RBP (33), `48 n` in R12 (34), the terms' buffer in R13 (35), `n` in R15
(36). -/
def Q2205 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1,
    L = got (g 31) (48 * (bs.getD (j + 1) default).terms.size) ++ Ld ++ Lf ++ L1 ∧
    CloneC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 32) (g 1002).toNat (deltaOf bs j).terms ∧ 0 < (bs.getD (j + 1) default).terms.size ∧
    (g 31).toNat % 8 = 0 ∧
    g 33 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧ g 34 = BitVec.ofNat 64 (48 * (bs.getD (j + 1) default).terms.size) ∧
    g 35 = tq (j + 1) ∧
    g 36 = BitVec.ofNat 64 (bs.getD (j + 1) default).terms.size ∧
    g 1001 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 2)

/-- **`memcpy(new, terms, 48 n)`** (2211): the new buffer in RDI (34) and R14 (36), the newest block; `48 n` in RDX
(32), the terms' buffer in RSI (33); the delta's terms' buffer in RBX (31); `group[j + 1]`'s address in RBP (35),
`n` in R15 (37). -/
def Q2211 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = (g 34, 48 * (bs.getD (j + 1) default).terms.size) :: Ld ++ Lf ++ L1 ∧
    CloneC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g 1002).toNat (deltaOf bs j).terms ∧ 0 < (bs.getD (j + 1) default).terms.size ∧
    g 34 ≠ 0 ∧ (g 34).toNat % 8 = 0 ∧
    g 32 = BitVec.ofNat 64 (48 * (bs.getD (j + 1) default).terms.size) ∧ g 33 = tq (j + 1) ∧
    g 35 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧
    g 36 = g 34 ∧ g 37 = BitVec.ofNat 64 (bs.getD (j + 1) default).terms.size ∧
    g 1001 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 2)

/-- **The terms copied** (2212): the clone's terms (`DeltaT`: buffer in R14 (33), capacity `n`); `group[j + 1]`'s
address in RBP (32), `n` in R15 (34). -/
def Q2212 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lc Ld Lf L1, L = Lc ++ Ld ++ Lf ++ L1 ∧
    CloneC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g 1002).toNat (deltaOf bs j).terms ∧
    DeltaT Lc d.dmem (g 33) (bs.getD (j + 1) default).terms.size (bs.getD (j + 1) default).terms ∧
    g 32 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧ g 34 = BitVec.ofNat 64 (bs.getD (j + 1) default).terms.size ∧
    g 1001 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 2)

/-- **The clone's terms** (2217): as at 2212, the last limb in R13 (32); region 7 (ghost 121) at `group[j + 1]`. -/
def Q2217 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lc Ld Lf L1, L = Lc ++ Ld ++ Lf ++ L1 ∧
    CloneC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g 1002).toNat (deltaOf bs j).terms ∧
    DeltaT Lc d.dmem (g 33) (bs.getD (j + 1) default).terms.size (bs.getD (j + 1) default).terms ∧
    g 121 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧ g 34 = BitVec.ofNat 64 (bs.getD (j + 1) default).terms.size ∧
    g 32 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 2)

/-- A block's `onto` as a word. -/
def ontoW (b : LeafBlock) : BitVec 64 := BitVec.ofNat 64 (if b.onto then 1 else 0)

/-- **`filled` full, `grow_one(&filled)`** (2223): as at 2217, `filled`'s address in RDI (32), the clone's `onto`
in RBP (33), `filled`'s length in R12 (34), the last limb in R13 (35), the terms' buffer in R14 (36), `n` in R15
(37); the clone's and the delta's terms apart from `filled`'s buffer. -/
def Q2223 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lc Ld Lf L1, L = Lc ++ Ld ++ Lf ++ L1 ∧
    CloneC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g 1002).toNat (deltaOf bs j).terms ∧
    DeltaT Lc d.dmem (g 36) (bs.getD (j + 1) default).terms.size (bs.getD (j + 1) default).terms ∧
    g 37 = BitVec.ofNat 64 (bs.getD (j + 1) default).terms.size ∧
    g 33 = ontoW (bs.getD (j + 1) default) ∧ g 34 = g 1262 ∧
    g 35 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 2) ∧ g 1262 = g 1260 ∧
    (∀ y ∈ Lc ++ Ld, Apart y.1 y.2 (g 1261) (88 * (g 1260).toNat)) ∧ g 32 = g 17 + BitVec.ofNat 64 2088

/-- **Room in `filled`** (2224): `filled`'s blocks `Lf1 ++ Lf2`, below its capacity; the clone's `onto` in RBP (32),
`filled`'s length in R12 (33), the last limb in R13 (34), the terms' buffer in R14 (35), `n` in R15 (36). -/
def Q2224 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lf1 Lc Ld Lf2 L1, L = Lf1 ++ Lc ++ Ld ++ Lf2 ++ L1 ∧
    CloneC bks L1 (Lf1 ++ Lf2) g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g 1002).toNat (deltaOf bs j).terms ∧
    DeltaT Lc d.dmem (g 35) (bs.getD (j + 1) default).terms.size (bs.getD (j + 1) default).terms ∧
    g 36 = BitVec.ofNat 64 (bs.getD (j + 1) default).terms.size ∧
    g 32 = ontoW (bs.getD (j + 1) default) ∧ g 33 = g 1262 ∧
    g 34 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 2) ∧ j + 1 < (g 1260).toNat

/-- **`filled`'s slot `j + 1`** (2227): as at 2224; region 7 (ghost 113) the slot, `88 (j + 1)` past `filled`'s
buffer. -/
def Q2227 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lf1 Lc Ld Lf2 L1, L = Lf1 ++ Lc ++ Ld ++ Lf2 ++ L1 ∧
    CloneC bks L1 (Lf1 ++ Lf2) g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g 1002).toNat (deltaOf bs j).terms ∧
    DeltaT Lc d.dmem (g 35) (bs.getD (j + 1) default).terms.size (bs.getD (j + 1) default).terms ∧
    g 36 = BitVec.ofNat 64 (bs.getD (j + 1) default).terms.size ∧
    g 32 = ontoW (bs.getD (j + 1) default) ∧ g 33 = g 1262 ∧
    g 34 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 2) ∧ j + 1 < (g 1260).toNat ∧
    g 113 = off (g 1261) (88 * (j + 1))

/-- **The delta's terms freed** (2242): `filled` the model's group's first `j + 2` blocks in `Lf1 ++ Lc ++ Lf2`,
apart from the delta's terms' buffer (RDI, ghost 31), capacity at `24(%rsp)` (1002). -/
def Q2242 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lf L2 L1, L = Lf ++ (g 31, 48 * (g 1002).toNat) :: L2 ++ L1 ∧
    GS' bks L1 g d w i Ln ns p ks cap xs bs tq ∧ g 1012 = BitVec.ofNat 64 cap ∧
    FilledIn (Lf ++ L2) d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 2)) ∧
    g 1262 = BitVec.ofNat 64 (j + 2) ∧ j + 1 < bs.length ∧ g 1013 = off (g 1020) (8 * (j + 1)) ∧
    g 1076 = BitVec.ofNat 64 (bs.length - j) ∧ (g 31, 48 * (g 1002).toNat) ∉ Lf

/-- **Freed** (2243): as at 1985. -/
def Q2243 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := (Q1985 bks i j)

/-- `memcpy(new, terms, 48 n)` at 2211, back at 2212. -/
def cpy2211 : CallB :=
  { B := c2212, p := 7, res := [], σ := some [(32, .var 35), (33, .var 36), (34, .var 37)],
    ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 34), (.rsi, .var 33), (.rdx, .var 32)] }

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **`group[j + 1]`'s block** at 2169: its words through region 7, its bounds. -/
theorem clone_loads {g : Nat → BitVec 64} {d : MachineData} {L1 Lf : List (BitVec 64 × Nat)} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j : Nat}
    (hW : WinC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j) (h121 : g 121 = BitVec.ofNat 64 (xs.getD (j + 1) 0)) :
    let env := c2169.envAt k g d
    env.base 7 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧ env.load 7 8 8 = tq (j + 1) ∧
      env.load 7 16 8 = BitVec.ofNat 64 (bs.getD (j + 1) default).terms.size ∧
          48 * (bs.getD (j + 1) default).terms.size < 2 ^ 64 ∧
      ((env.load 7 24 8).toNat = (bs.getD (j + 1) default).side ∧
        (env.load 7 32 8).toNat = (bs.getD (j + 1) default).offset ∧
        (env.load 7 40 8).toNat = (bs.getD (j + 1) default).kappa ∧
        (env.load 7 48 8).toNat = (bs.getD (j + 1) default).rows ∧
        env.load 7 56 8 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 0) ∧
        env.load 7 64 8 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 1)) ∧
      env.load 7 72 8 = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart 2) ∧
      InL L1 (BitVec.ofNat 64 (xs.getD (j + 1) 0)) 88 ∧
      (0 < (bs.getD (j + 1) default).terms.size → InL L1 (tq (j + 1)) (48 * (bs.getD (j + 1) default).terms.size)) ∧
        NoWrap (tq (j + 1)) (48 * (bs.getD (j + 1) default).terms.size) ∧
      LeafBlockAt d.dmem (BitVec.ofNat 64 (xs.getD (j + 1) 0)) (tq (j + 1)) (bs.getD (j + 1) default) := by
  intro env
  have hrsA : c2169.rs = rsF ++ [(121, 88), (122, 88), (1029, 88)] := rfl
  have hb := hW.1.2.1
  have hj := hW.2.2.2.2.1
  have hxl : bs.length = xs.length := hb.1
  obtain ⟨hlb, hin, -, hti, htw⟩ := hb.2 (j + 1) (by omega)
  have e1 : bs.getD (j + 1) default = bs[j + 1] := getD_lt default (by omega)
  have hb7 : env.base 7 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by
    rw [Env.base_eq (show env.regions[7]? = some (g 121, 88) by
      show (c2169.regions g)[7]? = _
      rw [Cut.regions_get, hrsA, rsF_eq]; rfl), h121]
  have hlb7 := hlb
  rw [← hb7] at hlb7
  obtain ⟨l8, l16, l24, l32, l40, l48, l56, l64, l72⟩ := lb_loads (env := env) hlb7
  have hn : bs[j + 1].terms.size < 2 ^ 64 := by
    obtain ⟨⟨⟨c, -, -, hn, -⟩, -⟩, -⟩ := hlb
    exact hn.1
  refine ⟨hb7, l8, by rw [l16, e1], by rw [e1]; unfold NoWrap at htw; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    by rw [l72, e1], hin, by rw [e1]; exact hti, by rw [e1]; exact htw, by rw [e1]; exact hlb⟩
  · rw [l24, toNat_ofNat_lt hlb.2.1.1, e1]
  · rw [l32, toNat_ofNat_lt hlb.2.2.1.1, e1]
  · rw [l40, toNat_ofNat_lt hlb.2.2.2.1.1, e1]
  · rw [l48, toNat_ofNat_lt hlb.2.2.2.2.1.1, e1]
  · rw [l56, e1]
  · rw [l64, e1]

/-- The ghosts the clone's edges out of 2169 keep. -/
def keepCG : List Nat := gsG' ++ [31, 1012, 1013, 1076, 1260, 1261, 1262]

/-- **The clone with terms** (2169 to 2204): its fields read, `__rust_alloc(48 n, 8)` next. -/
theorem e2169_2204 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2169
      (BaseB rt S σ0 m0 a c2169 (Q2169 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2169 l2169_2204 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2169.envAt k g st.data) k st')
    (hge : ¬(g 33).toNat < ((c2169.envAt k g st.data).load 7 16 8).toNat)
    (hnz : (c2169.envAt k g st.data).load 7 16 8 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2204 (BaseB rt S σ0 m0 a c2204 (Q2204 bks i j))
      (gOf (sigmaOf c2169 c2204 lf.S) (c2169.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2204.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hW, hD, h33, h121, -, h13⟩ := hq
  subst hL
  set env := c2169.envAt k g st.data with henv
  set g' := gOf (sigmaOf c2169 c2204 lf.S) env with hg'
  have hkp : ∀ q ∈ keepCG, g' q = g q := keepG hσ _ (by decide)
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  obtain ⟨hb7, l8, l16, h48, ⟨f8, f9, f10, f11, f4, f5⟩, l72, -, -, -, -⟩ := clone_loads (k := k) (d := st.data) hW h121
  obtain ⟨hG, h12, hF, h62, hj, h76, -⟩ := hW
  have hsz : ¬(deltaOf bs j).terms.size < (bs.getD (j + 1) default).terms.size := by
    have := hD.1
    have := hD.2.1
    rw [h33, l16, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at hge
    exact hge
  have hn0 : 0 < (bs.getD (j + 1) default).terms.size := Nat.pos_of_ne_zero fun h0 => hnz (by rw [l16, h0]; rfl)
  refine ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl,
    ⟨GS'.keep hG (fun q hq => hkp q (List.mem_append_left _ hq)) fun q hq => hk q (inBlk3 (.inr (.inr hq))),
      (hkp 1012 (by simp [keepCG])).trans h12,
      by
        rw [hkp 1261 (by simp [keepCG]), hkp 1260 (by simp [keepCG])]
        exact hF.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inr (.inl hq))),
      (hkp 1262 (by simp [keepCG])).trans h62, hj, (hkp 1076 (by simp [keepCG])).trans h76,
      by rw [hkp 1013 (by simp [keepCG]), hkp 1020 (by simp [keepCG, gsG']), h13],
      by simp only [nextOf, hsz, ↓reduceIte],
      by rw [hg', hσ]; exact f8, by rw [hg', hσ]; exact f9, by rw [hg', hσ]; exact f10, by rw [hg', hσ]; exact f11,
      by rw [hg', hσ]; exact f4, by rw [hg', hσ]; exact f5⟩,
    by
      rw [hkp 31 (by simp [keepCG]), show g' 1002 = g 32 by rw [hg', hσ]; rfl]
      exact hD.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inl hq)),
    hn0, by rw [hg', hσ]; rfl, by rw [hg', hσ]; exact nbytes_eval l16 h48,
    by rw [hg', hσ]; show env.base 7 + BitVec.ofInt 64 0 = _; rw [hb7]; exact BitVec.add_zero _,
    by rw [hg', hσ]; exact nbytes_eval l16 h48, by rw [hg', hσ]; exact l8, by rw [hg', hσ]; exact l16,
    by rw [hg', hσ]; exact l72⟩

/-- **The clone without terms** (2169 to 2217): its fields read, its terms' buffer dangling. -/
theorem e2169_2217 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2169
      (BaseB rt S σ0 m0 a c2169 (Q2169 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2169 l2169_2217 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2169.envAt k g st.data) k st')
    (hz : (c2169.envAt k g st.data).load 7 16 8 = 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2217 (BaseB rt S σ0 m0 a c2217 (Q2217 bks i j))
      (gOf (sigmaOf c2169 c2217 lf.S) (c2169.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2217.rs = rsF ++ [(121, 88)] := rfl
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hW, hD, h33, h121, -, h13⟩ := hq
  subst hL
  set env := c2169.envAt k g st.data with henv
  set g' := gOf (sigmaOf c2169 c2217 lf.S) env with hg'
  have hkp : ∀ q ∈ keepCG ++ [121], g' q = g q := keepG hσ _ (by decide)
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  obtain ⟨-, -, l16, h48, ⟨f8, f9, f10, f11, f4, f5⟩, l72, hin1, -, -, -⟩ :=
    clone_loads (k := k) (d := st.data) hW h121
  obtain ⟨hG, h12, hF, h62, hj, h76, -⟩ := hW
  have hn0 : (bs.getD (j + 1) default).terms.size = 0 := by
    have := congrArg BitVec.toNat (l16.symm.trans hz)
    rwa [toNat_ofNat_lt (by omega)] at this
  have hsz : ¬(deltaOf bs j).terms.size < (bs.getD (j + 1) default).terms.size := by rw [hn0]; exact Nat.not_lt_zero _
  have g121 : g' 121 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := (hkp 121 (by simp)).trans h121
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 _ _ _ _ h7 h72 hne hb1 hb2 _ =>
      absurd ((only7 rfl h7 hb1).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, [], Ld, Lf, L1, rfl,
    ⟨GS'.keep hG (fun q hq => hkp q (by simp [keepCG, hq])) fun q hq => hk q (inBlk3 (.inr (.inr hq))),
      (hkp 1012 (by simp [keepCG])).trans h12,
      by
        rw [hkp 1261 (by simp [keepCG]), hkp 1260 (by simp [keepCG])]
        exact hF.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inr (.inl hq))),
      (hkp 1262 (by simp [keepCG])).trans h62, hj, (hkp 1076 (by simp [keepCG])).trans h76,
      by rw [hkp 1013 (by simp [keepCG]), hkp 1020 (by simp [keepCG, gsG']), h13],
      by simp only [nextOf, hsz, ↓reduceIte],
      by rw [hg', hσ]; exact f8, by rw [hg', hσ]; exact f9, by rw [hg', hσ]; exact f10, by rw [hg', hσ]; exact f11,
      by rw [hg', hσ]; exact f4, by rw [hg', hσ]; exact f5⟩,
    by
      rw [hkp 31 (by simp [keepCG]), show g' 1002 = g 32 by rw [hg', hσ]; rfl]
      exact hD.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inl hq)),
    by
      rw [hn0, show g' 33 = BitVec.ofNat 64 8 by rw [hg', hσ]; rfl]
      exact ⟨by rw [← hn0], by decide, .inl ⟨rfl, rfl, rfl⟩, fun t ht => absurd ht (by omega)⟩,
    g121, by rw [hg', hσ]; exact l16, by rw [hg', hσ]; exact l72⟩
  obtain rfl := only7 rfl h7 hb'
  rw [region7 hrs, g121, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  obtain ⟨x, hx, h1, h2⟩ := hin1
  exact ⟨x, by simp [hx], h1, h2⟩


/-- **The clone's terms' copy's `__rust_alloc(48 n, 8)`** (2204 to 2205). -/
theorem e2204_2205 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hral : RustAllocSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2204
      (BaseB rt S σ0 m0 a c2204 (Q2204 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2204 l2204_2205 lf = true)
    {st1 : MachineState} (hl : lf.Holds (c2204.envAt k g st.data) k st1)
    (hstop : lf.stop = .call rustAllocLabel 2205) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2205
      (BaseB rt S σ0 m0 a c2205 (Q2205 bks i j)) g' st2 (rtRel σ0.own)) st1 := by
  have hS : fsz ≤ S := by omega
  have hσ := leafOk_call_sigma rfl hok
  have hws := leafOk_call_ws rfl hok
  obtain ⟨-, -, -, -, -, -, w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, -, hC, -, hn0, h32, h33, -⟩ := hA.p
  have htw := (hC.1.2.1.2 (j + 1) (by have := hC.1.2.1.1; have := hC.2.2.2.2.1; omega)).2.2.2.2
  rw [← getD_lt default (show j + 1 < bs.length from hC.2.2.2.2.1)] at htw
  unfold NoWrap at htw
  have hrdi : (reg st1.data .rdi).toNat = (g 33).toNat := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 33) (by simp))]
    rfl
  have hrsi : (reg st1.data .rsi).toNat = 8 := by
    rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ (leafOk_call_arg hok (r := .rsi) (v := .var 32) (by simp))]
    show (g 32).toNat = _
    rw [h32]
    rfl
  have hpos : 0 < (g 33).toNat := by rw [h33, toNat_ofNat_lt (by omega)]; omega
  have hrs : c2205.rs = rsF ++ [] := (List.append_nil _).symm
  have hpsB : c2205.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2205.rs.length - 7)).all c2205.born.contains = true := by decide
  have hbd : c2205.bounds = alignF ++ [] := (List.append_nil _).symm
  refine (alloc_stepB h hSr hA (List.append_nil _).symm rfl hok hl hstop rfl rfl hrs hpsB hborn hbd
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ m.df = false)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (fun p ↦ p.toNat % (reg m .rsi).toNat = 0)) ∧ m'.df = false)
    (fun σ => hral σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; exact hpos, ⟨3, by rw [hrsi]⟩, h2⟩) (n := (g 33).toNat) hpos
    (al := fun p ↦ p.toNat % 8 = 0)
    (fun _ _ hq => by rw [hrdi, hrsi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ σ1 L hs1 hreg hq hs2 hkeep hal
  have hk0 := blk_kept h hS hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
    (by unfold limOf; rw [hws]; rfl)
  have hσ' : sigmaOf c2204 c2205 lf.S (exOf [(.rax, 31)] []) = [(32, .var 31), (33, .var 34), (34, .var 35),
    (35, .var 36), (36, .var 37)] := hσ
  simp only [CallB.ghosts]
  set g' := gC (sigmaOf c2204 c2205 lf.S (exOf [(.rax, 31)] [])) [(.rax, 31)] [] (c2204.envAt k g st.data)
    st2.data with hg'
  have hg : ∀ j, j ≠ 31 → g' j = (sv [(32, .var 31), (33, .var 34), (34, .var 35), (35, .var 36), (36, .var 37)] j).eval
      (c2204.envAt k g st.data) := fun j hj => by
    rw [hg', hσ', gC_sv]
    simp only [List.find?]
    split <;> simp_all
  have hkp : ∀ j, 37 < j → g' j = g j := fun j hj => (hg j (by omega)).trans (sv_eval_of (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _)
  have g31 : g' 31 = reg st2.data .rax := gC_rax _ 31 _ _
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hD, hn0, -, h33, h34, h35, h36, h37, h1001⟩ :=
    hq
  have htw := (hC.1.2.1.2 (j + 1) (by have := hC.1.2.1.1; have := hC.2.2.2.2.1; omega)).2.2.2.2
  rw [← getD_lt default (show j + 1 < bs.length from hC.2.2.2.2.1)] at htw
  unfold NoWrap at htw
  have e33 : (g 33).toNat = 48 * (bs.getD (j + 1) default).terms.size := by rw [h33, toNat_ofNat_lt (by omega)]
  have hkk : ∀ q, InBlk L q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    (hkeep q hq).trans (hk0 q hq)
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L) → ∀ q, InBlk Y q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hkk q (inBlk_sub hs hq)
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hs1.2.2.1.2 x hx).2.1.2.1
  have a31 : (g' 31).toNat % 8 = 0 := by
    rw [g31]
    by_cases h0 : reg st2.data .rax = 0
    · rw [h0]; rfl
    · exact hal h0
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1,
    by rw [g31, ← e33, hL]; simp only [List.append_assoc],
    hC.keep (fun q hq => hkp q (by simp [cloneCG, gsG', gctxG] at hq; omega))
      (fun x hx => hnw x (by rw [hL]; simp [hx])) (hup fun y hy => by rw [hL]; simp [hy])
      (hup fun y hy => by rw [hL]; simp [hy]),
    by
      rw [(hg 32 (by decide)).trans rfl, hkp 1002 (by decide)]
      exact hD.keep (fun x hx => hnw x (by rw [hL]; simp [hx])) (hup fun y hy => by rw [hL]; simp [hy]),
    hn0, a31, (hg 33 (by decide)).trans h34, (hg 34 (by decide)).trans h35, (hg 35 (by decide)).trans h36,
    (hg 36 (by decide)).trans h37, (hkp 1001 (by decide)).trans h1001⟩

/-- **The copy's buffer nonnull** (2205 to 2211): `memcpy`'s arguments. -/
theorem e2205_2211 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2205
      (BaseB rt S σ0 m0 a c2205 (Q2205 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2205 l2205_2211 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2205.envAt k g st.data) k st') (hnz : g 31 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2211 (BaseB rt S σ0 m0 a c2211 (Q2211 bks i j))
      (gOf (sigmaOf c2205 c2211 lf.S) (c2205.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2211.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hD, hn0, h8, h33, h34, h35, h36, h1001⟩ := hq
  have hgot : got (g 31) (48 * (bs.getD (j + 1) default).terms.size) = [(g 31,
      48 * (bs.getD (j + 1) default).terms.size)] := by unfold got; split <;> simp_all
  rw [hgot] at hL
  set g' := gOf (sigmaOf c2205 c2211 lf.S) (c2205.envAt k g st.data) with hg'
  have hkp : ∀ j, 37 < j → g' j = g j := fun j hj => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  have g34 : g' 34 = g 31 := by rw [hg', hσ]; rfl
  refine ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, by rw [g34, hL]; rfl,
    hC.keep (fun q hq => hkp q (by simp [cloneCG, gsG', gctxG] at hq; omega))
      (fun x hx => hnw x (by rw [hL]; simp [hx])) (hup fun y hy => by rw [hL]; simp [hy])
      (hup fun y hy => by rw [hL]; simp [hy]),
    by
      rw [show g' 31 = g 32 by rw [hg', hσ]; rfl, hkp 1002 (by decide)]
      exact hD.keep (fun x hx => hnw x (by rw [hL]; simp [hx])) (hup fun y hy => by rw [hL]; simp [hy]),
    hn0, by rw [g34]; exact hnz, by rw [g34]; exact h8, by rw [show g' 32 = g 34 by rw [hg', hσ]; rfl]; exact h34,
    by rw [show g' 33 = g 35 by rw [hg', hσ]; rfl]; exact h35,
    by rw [show g' 35 = g 33 by rw [hg', hσ]; rfl]; exact h33,
    by rw [g34]; rw [hg', hσ]; rfl, by rw [show g' 37 = g 36 by rw [hg', hσ]; rfl]; exact h36,
    (hkp 1001 (by decide)).trans h1001⟩

/-- **`memcpy(new, terms, 48 n)`** (2211 to 2212): the clone's terms `group[j + 1]`'s. -/
theorem e2211_2212 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hcpy : MemcpySpec Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2211
      (BaseB rt S σ0 m0 a c2211 (Q2211 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2211 (.callTo cpy2211) lf = true) {st1 : MachineState}
    (hl : lf.Holds (c2211.envAt k g st.data) k st1) (hstop : lf.stop = .call "memcpy" 2212) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2212
      (BaseB rt S σ0 m0 a c2212 (Q2212 bks i j)) g' st2 (rtRel σ0.own)) ∨ AtStop st2) st1 := by
  have hσ := leafOk_call_sigma (c := cpy2211) rfl hok
  have hd : ((.rdi, .var 34) : Reg64 × Sym) ∈ cpy2211.args := List.mem_cons_self
  have hs : ((.rsi, .var 33) : Reg64 × Sym) ∈ cpy2211.args := List.mem_cons_of_mem _ List.mem_cons_self
  have hn : ((.rdx, .var 32) : Reg64 × Sym) ∈ cpy2211.args :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine (e_copy (A := c2211) (Q' := (Q2212 bks i j)) h hSr hcpy (List.append_nil _).symm rfl hA
      (c := cpy2211) rfl rfl rfl
    rfl (List.append_nil _).symm (List.append_nil _).symm rfl hok hl hstop hd hs hn ?_ ?_).mono
    fun _ h => h.imp_left fun h => ⟨_, h⟩
  · rintro σ L ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, -, hn0, -, -, h32, h33, -⟩
    have hjb : j + 1 < bs.length := hC.2.2.2.2.1
    obtain ⟨-, hin, -, hti, htw⟩ := hC.1.2.1.2 (j + 1) hjb
    rw [← getD_lt default hjb] at hti htw
    have hn48 : 48 * (bs.getD (j + 1) default).terms.size < 2 ^ 64 := by have := htw; unfold NoWrap at this; omega
    have e32 : (g 32).toNat = 48 * (bs.getD (j + 1) default).terms.size := by rw [h32, toNat_ofNat_lt hn48]
    refine ⟨Ld ++ Lf ++ L1, by rw [hL, e32]; rfl, ?_, by rw [h33, e32]; exact htw⟩
    obtain ⟨x, hx, h1, h2⟩ := hti hn0
    exact ⟨x, by simp [hx], by rw [h33]; exact h1, by rw [h33, e32]; exact h2⟩
  · rintro st2 σ σ' L L' ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hD, hn0, hnz, h8, h32,
      h33, h35, h36, h37, h1001⟩ hL' hs2 hmov hk'
    have hjb : j + 1 < bs.length := hC.2.2.2.2.1
    obtain ⟨hlb, -, -, -, htw⟩ := hC.1.2.1.2 (j + 1) hjb
    rw [← getD_lt default hjb] at hlb htw
    have hn48 : 48 * (bs.getD (j + 1) default).terms.size < 2 ^ 64 := by have := htw; unfold NoWrap at this; omega
    have e32 : (g 32).toNat = 48 * (bs.getD (j + 1) default).terms.size := by rw [h32, toNat_ofNat_lt hn48]
    have hLL : L' = Ld ++ Lf ++ L1 := by rw [hL, e32] at hL'; exact (List.cons.inj hL').2.symm
    have hnw : ∀ x ∈ L',
        NoWrap x.1 x.2 := fun x hx => (hs2.2.2.1.2 x (by rw [hL']; exact List.mem_cons_of_mem _ hx)).2.1.2.1
    have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L') → ∀ q, InBlk Y q →
        st2.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk' q (inBlk_sub hs hq)
    rw [h33, e32] at hmov
    have hcopy := termbuf_move hlb.1.2 hmov
    set g' := cpy2211.ghosts c2211 lf.S (c2211.envAt k g st.data) st2.data with hg'
    have gv : ∀ j, g' j = (sv [(32, .var 35), (33, .var 36), (34, .var 37)] j).eval (c2211.envAt k g st.data) :=
      fun j => by
        show gC (sigmaOf c2211 cpy2211.B lf.S (exOf cpy2211.res cpy2211.resM)) cpy2211.res cpy2211.resM _ _ j = _
        rw [hσ]
        rfl
    have hkp : ∀ j, 34 < j → g' j = g j := fun j hj => (gv j).trans (sv_eval_of (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> dsimp only <;> omega) _)
    have g33 : g' 33 = g 34 := (gv 33).trans (h36.trans rfl)
    refine ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, [(g 34, 48 * (bs.getD (j + 1) default).terms.size)], Ld, Lf, L1,
        by rw [hL]; rfl,
      hC.keep (fun q hq => hkp q (by simp [cloneCG, gsG', gctxG] at hq; omega))
        (fun x hx => hnw x (by rw [hLL]; simp [hx])) (hup fun y hy => by rw [hLL]; simp [hy])
        (hup fun y hy => by rw [hLL]; simp [hy]),
      by
        rw [show g' 31 = g 31 from gv 31, hkp 1002 (by decide)]
        exact hD.keep (fun x hx => hnw x (by rw [hLL]; simp [hx])) (hup fun y hy => by rw [hLL]; simp [hy]),
      by
        rw [g33]
        exact ⟨Nat.le_refl _, hn48, .inr ⟨hn0, rfl, hnz, h8⟩, hcopy⟩,
      (gv 32).trans h35, (gv 34).trans h37, (hkp 1001 (by decide)).trans h1001⟩

omit [Host] in
/-- A block's `onto` byte, loaded and zero-extended. -/
theorem onto_zext [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) {lb : LeafBlock}
    (h : BytesAt env.mem0 (off b 80) [if lb.onto then 1 else 0]) :
    (Sym.un (.zext .W8) .W32 (.load r 80 1)).eval env = ontoW lb := by
  show UnOp.apply (.zext .W8) .W32 (env.load r 80 1) = _
  rw [Env.load_of_bytesAt (bs := [if lb.onto then 1 else 0]) (n := 1) rfl (by rw [Env.base_eq hb]; exact h)]
  unfold ontoW
  cases lb.onto <;> decide

omit [Host] in
/-- The `onto` byte written back. -/
theorem onto_trunc [Kraken.Labels] {env : Env} {lb : LeafBlock} (h : env.vars 32 = ontoW lb) :
    (List.range 1).map (Sym.byteOf ((Sym.un .trunc .W8 (.var 32)).eval env)) = [if lb.onto then 1 else 0] := by
  show [Sym.byteOf (UnOp.apply .trunc .W8 (env.vars 32)) 0] = _
  rw [h]
  unfold ontoW
  cases lb.onto <;> decide

/-- **The clone's terms** (2212 to 2217): region 7 at `group[j + 1]`. -/
theorem e2212_2217 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2212
      (BaseB rt S σ0 m0 a c2212 (Q2212 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2212 l2212_2217 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2212.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2217 (BaseB rt S σ0 m0 a c2217 (Q2217 bks i j))
      (gOf (sigmaOf c2212 c2217 lf.S) (c2212.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2217.rs = rsF ++ [(121, 88)] := rfl
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lc, Ld, Lf, L1, hL, hC, hD, hDc, h32, h34, h1001⟩ := hq
  subst hL
  set g' := gOf (sigmaOf c2212 c2217 lf.S) (c2212.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ cloneCG ++ [31, 33, 34, 1002], g' q = g q := keepG hσ _ (by decide)
  have hnw : ∀ x ∈ Lc ++ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ Lc ++ Ld ++ Lf ++ L1) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  have g121 : g' 121 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by rw [hg', hσ]; exact h32
  obtain ⟨-, hin1, -, -, -⟩ := hC.1.2.1.2 (j + 1) hC.2.2.2.2.1
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 _ _ _ _ h7 h72 hne hb1 hb2 _ =>
      absurd ((only7 rfl h7 hb1).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Lc, Ld, Lf, L1, rfl,
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx]))
      (hup fun y hy => by simp [hy]) (hup fun y hy => by simp [hy]),
    by
      rw [hkp 31 (by simp), hkp 1002 (by simp)]
      exact hD.keep (fun x hx => hnw x (by simp [hx])) (hup fun y hy => by simp [hy]),
    by
      rw [hkp 33 (by simp)]
      exact hDc.keep (fun x hx => hnw x (by simp [hx])) (hup fun y hy => by simp [hy]),
    g121, (hkp 34 (by simp)).trans h34, by rw [hg', hσ]; exact h1001⟩
  obtain rfl := only7 rfl h7 hb'
  rw [region7 hrs, g121, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  obtain ⟨x, hx, h1, h2⟩ := hin1
  exact ⟨x, by simp [hx], h1, h2⟩

/-- The clone's facts at 2217: `group[j + 1]`'s block at region 7. -/
theorem clone_onto {g : Nat → BitVec 64} {d : MachineData} {L1 Lf : List (BitVec 64 × Nat)} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j : Nat}
    (hC : CloneC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j) (h121 : g 121 = BitVec.ofNat 64 (xs.getD (j + 1) 0)) :
    (Sym.un (.zext .W8) .W32 (.load 7 80 1)).eval (c2217.envAt k g d) = ontoW (bs.getD (j + 1) default) := by
  have hjb : j + 1 < bs.length := hC.2.2.2.2.1
  obtain ⟨hlb, -⟩ := hC.1.2.1.2 (j + 1) hjb
  rw [← getD_lt default hjb] at hlb
  refine onto_zext (show (c2217.envAt k g d).regions[7]? = some (g 121, 88) from region7 rfl g) ?_
  rw [h121]
  exact hlb.2.2.2.2.2.2

/-- **Room in `filled`** (2217 to 2224). -/
theorem e2217_2224 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2217
      (BaseB rt S σ0 m0 a c2217 (Q2217 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2217 l2217_2224 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2217.envAt k g st.data) k st') (hne : g 1262 ≠ g 1260) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2224 (BaseB rt S σ0 m0 a c2224 (Q2224 bks i j))
      (gOf (sigmaOf c2217 c2224 lf.S) (c2217.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2224.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lc, Ld, Lf, L1, hL, hC, hD, hDc, h121, h34, h32⟩ := hq
  subst hL
  set g' := gOf (sigmaOf c2217 c2224 lf.S) (c2217.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ cloneCG ++ [31, 1002], g' q = g q := keepG hσ _ (by decide)
  have hnw : ∀ x ∈ Lc ++ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ Lc ++ Ld ++ Lf ++ L1) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  have hon := clone_onto (k := k) (d := st.data) hC h121
  refine ⟨(reg0 (L := Lc ++ Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Lc ++ Ld ++ Lf ++ L1) hrs).2,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, [], Lc, Ld, Lf, L1,
    by simp only [List.nil_append],
    by
      rw [List.nil_append]
      exact hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx]))
        (hup fun y hy => by simp [hy]) (hup fun y hy => by simp [hy]),
    by
      rw [hkp 31 (by simp), hkp 1002 (by simp)]
      exact hD.keep (fun x hx => hnw x (by simp [hx])) (hup fun y hy => by simp [hy]),
    by
      rw [show g' 35 = g 33 by rw [hg', hσ]; rfl]
      exact hDc.keep (fun x hx => hnw x (by simp [hx])) (hup fun y hy => by simp [hy]),
    by rw [show g' 36 = g 34 by rw [hg', hσ]; rfl]; exact h34, by rw [hg', hσ]; exact hon,
    by rw [show g' 33 = g 1262 by rw [hg', hσ]; rfl, hkp 1262 (by simp [cloneCG])],
    by rw [show g' 34 = g 32 by rw [hg', hσ]; rfl]; exact h32, ?_⟩
  rw [hkp 1260 (by simp [cloneCG])]
  have hF := hC.2.2.1
  have h62 := hC.2.2.2.1
  have hjb := hC.2.2.2.2.1
  have hle := hF.2.1
  rw [List.length_take, filledOf_length] at hle
  refine Nat.lt_of_le_of_ne (by omega) fun he => hne ?_
  rw [h62, he, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`filled` full** (2217 to 2223): `grow_one(&filled)` next. -/
theorem e2217_2223 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2217
      (BaseB rt S σ0 m0 a c2217 (Q2217 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2217 l2217_2223 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2217.envAt k g st.data) k st') (heq : g 1262 = g 1260) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2223 (BaseB rt S σ0 m0 a c2223 (Q2223 bks i j))
      (gOf (sigmaOf c2217 c2223 lf.S) (c2217.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2223.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lc, Ld, Lf, L1, hL, hC, hD, hDc, h121, h34, h32⟩ := hq
  subst hL
  set g' := gOf (sigmaOf c2217 c2223 lf.S) (c2217.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ cloneCG ++ [17, 31, 1002], g' q = g q := keepG hσ _ (by decide)
  have hnw : ∀ x ∈ Lc ++ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ Lc ++ Ld ++ Lf ++ L1) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  have hon := clone_onto (k := k) (d := st.data) hC h121
  have hapd : ∀ y ∈ Lc ++ Ld, Apart y.1 y.2 (g 1261) (88 * (g 1260).toNat) := fun y hy =>
    (List.pairwise_append.mp (List.pairwise_append.mp hs'.2.2.1.1).1).2.2 y hy _ hC.2.2.1.1
  have hb0 : (c2217.envAt k g st.data).regions[0]? = some (g 17, fsz + 72) := rfl
  refine ⟨(reg0 (L := Lc ++ Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Lc ++ Ld ++ Lf ++ L1) hrs).2,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Lc, Ld, Lf, L1, rfl,
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx]))
      (hup fun y hy => by simp [hy]) (hup fun y hy => by simp [hy]),
    by
      rw [hkp 31 (by simp), hkp 1002 (by simp)]
      exact hD.keep (fun x hx => hnw x (by simp [hx])) (hup fun y hy => by simp [hy]),
    by
      rw [show g' 36 = g 33 by rw [hg', hσ]; rfl]
      exact hDc.keep (fun x hx => hnw x (by simp [hx])) (hup fun y hy => by simp [hy]),
    by rw [show g' 37 = g 34 by rw [hg', hσ]; rfl]; exact h34, by rw [hg', hσ]; exact hon,
    by rw [show g' 34 = g 1262 by rw [hg', hσ]; rfl, hkp 1262 (by simp [cloneCG])],
    by rw [show g' 35 = g 32 by rw [hg', hσ]; rfl]; exact h32,
    by rw [hkp 1262 (by simp [cloneCG]), hkp 1260 (by simp [cloneCG])]; exact heq,
    by rw [hkp 1261 (by simp [cloneCG]), hkp 1260 (by simp [cloneCG])]; exact hapd, ?_⟩
  rw [hkp 17 (by simp), hg', hσ]
  show (c2217.envAt k g st.data).base 0 + BitVec.ofInt 64 2088 = _
  rw [Env.base_eq hb0]
  rfl

/-- **`grow_one(&filled)`** (2223 to 2224): `filled`'s buffer grown, its blocks moved, room for the clone. -/
theorem e2223_2224 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hgrow : LeafBlockGrowOneSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2223
      (BaseB rt S σ0 m0 a c2223 (Q2223 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2223 l2223_2224 lf = true) {st1 : MachineState}
    (hl : lf.Holds (c2223.envAt k g st.data) k st1) (hstop : lf.stop = .call leafBlockGrowOneLabel 2224) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2224
      (BaseB rt S σ0 m0 a c2224 (Q2224 bks i j)) g' st2 (rtRel σ0.own)) ∨ AtStop st2) st1 := by
  have hσ := leafOk_call_sigma rfl hok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h32⟩ := hA.p
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 2088 :=
    (hl.1.regs .rdi _ (leafOk_call_arg hok List.mem_cons_self)).trans h32
  -- `filled` not empty: its capacity `j + 1`
  have hpos : ∀ σ L, (Q2223 bks i j) σ L g st.data → g 1260 ≠ 0 := fun σ L hq => by
    obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lc, Ld, Lf, L1, -, hC, -, -, -, -, -, -, heq, -⟩ := hq
    have h62 : g 1260 = BitVec.ofNat 64 (j + 1) := heq ▸ hC.2.2.2.1
    have hl64 : j + 1 < 2 ^ 64 := by
      have hle := hC.2.2.1.2.1
      rw [List.length_take, filledOf_length] at hle
      have := (g 1260).isLt
      have := hC.2.2.2.2.1
      omega
    intro h0
    have := congrArg BitVec.toNat (h62.symm.trans h0)
    rw [toNat_ofNat_lt hl64] at this
    exact absurd this (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
  -- no `CapacityOverflow`: `filled` holds at most the group's `201` blocks
  have hfits : GrowOneFitsB 88 8 ⟨g 1260, g 1261⟩ := by
    obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
    obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lc, Ld, Lf, L1, -, hC, -, -, -, -, -, -, heq, -⟩ := hq
    have h62 : g 1260 = BitVec.ofNat 64 (j + 1) := heq ▸ hC.2.2.2.1
    have hb := hC.1.bs_le
    have hj := hC.2.2.2.2.1
    exact growOneFitsB_of (by show (g 1260).toNat = j + 1; rw [h62, toNat_ofNat_lt (by omega)]) (by omega)
  refine grown_stepB (sz := 88) (align := 8) (o := 2088) (gc := 1260) (gp := 1261)
    (Pre := fun σ hd => GrowOnePreFor 88 rt Sr σ hd) (Post := fun σ hd => GrowOnePostFor 88 8 rt Sr σ hd)
    (Fits := fun hd _ => GrowOneFitsB 88 8 hd) h hSr (fun σ hd => SpecOrStop.inB (hgrow σ hd) _)
    hA (List.append_nil _).symm rfl (by decide) (by decide) (by decide) (by decide) (by decide) hok hl hstop rfl rfl
    rfl rfl rfl rfl (List.append_nil _).symm (List.append_nil _).symm rfl
    (fun σ L hq => ?_) hrdi hfits
    (fun σ hdf hrt hraw h63 hbl hdis hno hgot => ⟨hdf, hrt, hraw, h63, hbl, hdis, hno, hgot⟩)
    (fun σ d2 hq => GrownPost.mono (fun c (hc : c = max (2 * (g 1260).toNat) 4) => by
      rw [hc]
      rcases Nat.lt_or_ge (g 1260).toNat 4 with h4 | h4
      · exact Nat.lt_of_lt_of_le h4 (Nat.le_max_right _ _)
      · exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)) hq) ?_
  · have hc0 := hpos σ L hq
    obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lc, Ld, Lf, L1, hL, hC, -⟩ := hq
    intro x hx
    rw [block_pos hc0, List.mem_singleton] at hx
    subst hx
    rw [hL]
    have := hC.2.2.1.1
    simp only [List.mem_append] at this ⊢
    tauto
  intro st2 σ σ' L h' hq hs2 hkeep hkB hroom hcap' hby hmap hnwL hnwN hal g1260 g1261
  have hc0 := hpos σ L hq
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lc, Ld, Lf, L1, hL, hC, hD, hDc, h37, h33, h34, h35, heq,
    hapd, -⟩ := hq
  obtain ⟨hG, h12, hF, h62, hj, h76, h13, hn, f8, f9, f10, f11, f4, f5⟩ := hC
  have hcj : (g 1260).toNat = j + 1 := by
    have hle := hF.2.1
    rw [List.length_take, filledOf_length] at hle
    have := (g 1260).isLt
    rw [← heq, h62, toNat_ofNat_lt (by omega)]
  set x := (g 1261, 88 * (g 1260).toNat) with hx
  have hxm : x ∈ [] ++ Lf := hF.1
  have hxd : x ∉ Lc ++ Ld := fun hm => by
    have := hapd x hm
    unfold Apart at this
    dsimp only [x] at this
    omega
  obtain ⟨A, B, herase, hAB, hBA⟩ := erase_mid (Ld := Lc ++ Ld) (L1 := L1) hxm hxd
  simp only [List.nil_append] at herase hAB hBA
  have hfl : [x].foldl List.erase L = A ++ (Lc ++ Ld) ++ B ++ L1 := by rw [hL]; exact herase
  rw [block_pos hc0, hfl] at hs2 hkeep ⊢
  simp only [CallB.ghosts] at g1260 g1261 ⊢
  rw [hσ] at g1260 g1261 ⊢
  set g' := gC [(32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36), (36, .var 37)] []
    [(0, 2088, 1260), (0, 2096, 1261)] (c2223.envAt k g st.data) st2.data with hg'
  have gs : g' 31 = g 31 ∧ g' 32 = g 33 ∧ g' 33 = g 34 ∧ g' 34 = g 35 ∧ g' 35 = g 36 ∧ g' 36 = g 37 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hkp : ∀ q ∈ gsG' ++ [1002, 1004, 1005, 1008, 1009, 1010, 1011, 1012, 1013, 1076, 1262], g' q = g q :=
    fun q hq => by
      have hne : 37 < q ∧ q ≠ 1260 ∧ q ≠ 1261 := by
        simp only [gsG', gctxG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        omega
      have hnone : ([(0, 2088, 1260), (0, 2096, 1261)] : List (Nat × Nat × Nat)).find? (fun x => x.2.2 == q) =
          none := by
        simp only [List.find?, beq_false_of_ne (Ne.symm hne.2.1), beq_false_of_ne (Ne.symm hne.2.2)]
      rw [hg']
      unfold gC
      rw [hnone]
      refine sv_eval_of (fun x hx => ?_) _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  -- the blocks' bytes
  have hk2 : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ A ++ (Lc ++ Ld) ++ B ++ L1) →
      ∀ q, InBlk Y q → st2.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hkeep q (inBlk_sub hs hq)
  have hLx : ∀ y ∈ A ++ (Lc ++ Ld) ++ B ++ L1, y ∈ L := fun y hy => by
    rw [← hfl] at hy
    simp only [List.foldl_cons, List.foldl_nil] at hy
    exact List.mem_of_mem_erase hy
  have hcap64 := h'.cap.isLt
  have hncap : (g' 1260).toNat = h'.cap.toNat := by rw [g1260, toNat_ofNat_lt hcap64]
  have hpr := hs2.2.2.1.1
  rw [List.pairwise_cons] at hpr
  have hxL : x ∈ L := by
    rw [hL]
    simp only [List.mem_append]
    exact .inl (.inr hF.1)
  have hxw := hnwL x hxL
  unfold NoWrap at hxw
  dsimp only [x] at hxw
  have hmv : Moved st.data.dmem (g 1261) st2.data.dmem h'.ptr (88 * (g 1260).toNat) := fun o ho => by
    rw [moved_of_bytes hby hmap o ho]
    exact hkB _ ⟨x, hxL, by dsimp only [x]; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by dsimp only [x]; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hF' : FilledIn ((h'.ptr, 88 * h'.cap.toNat) :: A ++ B) st2.data.dmem h'.ptr h'.cap.toNat
      ((filledOf bs).take (j + 1)) :=
    hF.moved (fun y hy => hnwL y (by rw [hL]; simp only [List.mem_append]; exact .inl (.inr hy))) hmv
      (fun y hy hne q h1 h2 => hk2 (Y := [y]) (fun z hz => by
        rw [List.mem_singleton] at hz
        subst hz
        have := hBA _ hy hne
        simp only [List.mem_append] at this ⊢
        tauto) q ⟨y, List.mem_singleton_self _, h1, h2⟩) List.mem_cons_self (by omega)
      (fun y hy hne => List.mem_cons_of_mem _ (hBA y hy hne))
      (fun y hy hne => Apart.symm' (hpr.1 y (by
        have := hBA y hy hne
        simp only [List.mem_append] at this ⊢
        tauto)))
  have hnwY : ∀ y ∈ A ++ (Lc ++ Ld) ++ B ++ L1, NoWrap y.1 y.2 := fun y hy => hnwL y (hLx y hy)
  refine ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, (h'.ptr, 88 * h'.cap.toNat) :: A, Lc, Ld, B, L1,
    by simp only [List.cons_append, List.append_assoc],
    ⟨GS'.keep hG (fun q hq => hkp q (List.mem_append_left _ hq)) (hk2 fun y hy => by simp [hy]),
      (hkp 1012 (by simp)).trans h12, by rw [g1261, hncap]; exact hF', (hkp 1262 (by simp)).trans h62, hj,
      (hkp 1076 (by simp)).trans h76, by rw [hkp 1013 (by simp), hkp 1020 (by simp [gsG'])]; exact h13, hn,
      by rw [hkp 1008 (by simp)]; exact f8, by rw [hkp 1009 (by simp)]; exact f9,
      by rw [hkp 1010 (by simp)]; exact f10, by rw [hkp 1011 (by simp)]; exact f11,
      (hkp 1004 (by simp)).trans f4, (hkp 1005 (by simp)).trans f5⟩,
    by
      rw [gs.1, hkp 1002 (by simp)]
      exact hD.keep (fun y hy => hnwY y (by simp [hy])) (hk2 fun y hy => by simp [hy]),
    by
      rw [gs.2.2.2.2.1]
      exact hDc.keep (fun y hy => hnwY y (by simp [hy])) (hk2 fun y hy => by simp [hy]),
    gs.2.2.2.2.2.trans h37, gs.2.1.trans h33, by rw [gs.2.2.1, hkp 1262 (by simp)]; exact h34,
    gs.2.2.2.1.trans h35, by rw [hncap]; omega⟩

/-- **`filled`'s slot `j + 1`** (2224 to 2227): region 7 at `filled`'s buffer plus `88 (j + 1)`. -/
theorem e2224_2227 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2224
      (BaseB rt S σ0 m0 a c2224 (Q2224 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2224 l2224_2227 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2224.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2227 (BaseB rt S σ0 m0 a c2227 (Q2227 bks i j))
      (gOf (sigmaOf c2224 c2227 lf.S) (c2224.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2227.rs = rsF ++ [(113, 88)] := rfl
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Lc, Ld, Lf2, L1, hL, hC, hD, hDc, h36, h32, h33, h34,
    hlt⟩ := hq
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf c2224 c2227 lf.S) (c2224.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ cloneCG ++ [31, 32, 33, 34, 35, 36, 1002], g' q = g q := keepG hσ _ (by decide)
  have hsub : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  have hm := hC.2.2.1.1
  have hmL : (g 1261, 88 * (g 1260).toNat) ∈ L := by
    rw [hL]
    simp only [List.mem_append] at hm ⊢
    tauto
  have hfw := hnw _ hmL
  unfold NoWrap at hfw
  dsimp only at hfw
  have h62 := hC.2.2.2.1
  have g113 : g' 113 = off (g 1261) (88 * (j + 1)) := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 1261) (BinOp.apply .mul .W64 (g 33) (BitVec.ofNat 64 88)) = _
    rw [add_eq, mul_eq, h33, h62, off, ← BitVec.ofNat_mul, Nat.mul_comm]
  have t113 : (g' 113).toNat = (g 1261).toNat + 88 * (j + 1) := by rw [g113]; exact off_toNat (by omega)
  have hin : InL L (g' 113) 88 := ⟨_, hmL, by dsimp only; omega, by dsimp only; omega⟩
  have hLs : ∀ y ∈ Lf1 ++ Lc ++ Ld ++ Lf2 ++ L1, y ∈ L := fun y hy => by rw [hL]; exact hy
  refine ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, alias_add hrs rfl (by rw [hg', hσ]; exact (add_eq _ _).symm ▸ rfl),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Lc, Ld, Lf2, L1, hL,
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (hLs x (by
        simp only [List.mem_append] at hx ⊢; tauto)))
      (hsub fun y hy => hLs y (by simp [hy])) (hsub fun y hy => hLs y (by
        simp only [List.mem_append] at hy ⊢; tauto)),
    by
      rw [hkp 31 (by simp), hkp 1002 (by simp)]
      exact hD.keep (fun x hx => hnw x (hLs x (by simp [hx]))) (hsub fun y hy => hLs y (by simp [hy])),
    by
      rw [hkp 35 (by simp)]
      exact hDc.keep (fun x hx => hnw x (hLs x (by simp [hx]))) (hsub fun y hy => hLs y (by simp [hy])),
    (hkp 36 (by simp)).trans h36, (hkp 32 (by simp)).trans h32,
    by rw [hkp 33 (by simp), hkp 1262 (by simp [cloneCG])]; exact h33, (hkp 34 (by simp)).trans h34,
    by rw [hkp 1260 (by simp [cloneCG])]; exact hlt, by rw [g113, hkp 1261 (by simp [cloneCG])]⟩

/-- **The clone written** (out of 2227): `filled` the model's group's first `j + 2` blocks, in `Lf1 ++ Lc ++ Lf2`;
the group's facts and the delta's terms kept. -/
theorem slot2227 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2227
      (BaseB rt S σ0 m0 a c2227 (Q2227 bks i j)) g st (rtRel σ0.own))
    {σ : RtState} {L : List (BitVec 64 × Nat)} (hs' : StateB rt σ0 m0 a σ L st'.data)
    (hreg : RegOk σ0 S m0 c2227 entryB g L) (hq : (Q2227 bks i j) σ L g st.data) {Sy : SState}
    (hm : Match (c2227.envAt k g st.data) Sy st'.data) (hws : Sy.mem = clone2227W)
    (hw : writesWithin Sy (limOf Sy) = true) (hlim : LimOk c2227 entryB (limOf Sy) = true) :
    ∃ w Ln ns p ks cap xs bs tq Lf1 Lc Ld Lf2 L1, L = Lf1 ++ Lc ++ Ld ++ Lf2 ++ L1 ∧
      GS' bks L1 g st'.data w i Ln ns p ks cap xs bs tq ∧ g 1012 = BitVec.ofNat 64 cap ∧
      FilledIn (Lf1 ++ Lc ++ Lf2) st'.data.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 2)) ∧
      g 33 = BitVec.ofNat 64 (j + 1) ∧ j + 1 < bs.length ∧ g 1013 = off (g 1020) (8 * (j + 1)) ∧
      g 1076 = BitVec.ofNat 64 (bs.length - j) ∧
        DeltaT Ld st'.data.dmem (g 31) (g 1002).toNat (deltaOf bs j).terms := by
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Lc, Ld, Lf2, L1, hL, hC, hD, hDc, h36, h32, h33, h34, hlt,
    h113⟩ := hq
  subst hL
  obtain ⟨hG, h12, hF, h62, hj, h76, h13, hn, f8, f9, f10, f11, f4, f5⟩ := hC
  set env := c2227.envAt k g st.data with henv
  have hB := hs'.2.2.1
  have hnw : ∀ x ∈ Lf1 ++ Lc ++ Ld ++ Lf2 ++ L1, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  have hm1 := hF.1
  set fp := g 1261 with hfp
  set fcap := (g 1260).toNat with hfcap
  have hmf : ∀ x ∈ Lf1 ++ Lf2, x ∈ Lf1 ++ Lc ++ Ld ++ Lf2 ++ L1 := fun x hx => by
    simp only [List.mem_append] at hx ⊢
    tauto
  have hfw := hnw _ (hmf _ hm1)
  unfold NoWrap at hfw
  dsimp only at hfw
  have t113 : (g 113).toNat = fp.toNat + 88 * (j + 1) := by rw [h113]; exact off_toNat (by omega)
  -- the blocks other than `filled`'s apart from it
  have hapo : ∀ x ∈ Lc ++ Ld ++ L1, Apart x.1 x.2 fp (88 * fcap) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have hpr' := hB.1
      rw [show Lf1 ++ Lc ++ Ld ++ Lf2 ++ L1 = Lf1 ++ (Lc ++ Ld) ++ (Lf2 ++ L1) by simp only [List.append_assoc]]
        at hpr'
      exact apart_mid hpr' x hx _ (by simp only [List.mem_append] at hm1 ⊢; tauto)
    · exact Apart.symm' ((List.pairwise_append.mp hB.1).2.2 _ (by simp only [List.mem_append] at hm1 ⊢; tauto) x hx)
  have hrsA : c2227.rs = rsF ++ [(113, 88)] := rfl
  have hb7 : (c2227.regions g)[7]? = some (g 113, 88) := region7 hrsA g
  have h7 : (limOf Sy).all (fun r => r.1 == 0 || (r.1 == 7 && decide (r.2.2 ≤ 88))) = true := by
    rw [show limOf Sy = Sy.mem.map (fun w => (w.r, w.off, w.off + w.n)) from rfl, hws]
    decide
  have hkept := fun q hq hout => kept_slotN h hS hA hreg hB hm hw hlim h7 hb7 (q := q) hq hout
  have hout : ∀ x ∈ Lc ++ Ld ++ L1, ∀ q : BitVec 64, x.1.toNat ≤ q.toNat → q.toNat < x.1.toNat + x.2 →
      q.toNat < (g 113).toNat ∨ (g 113).toNat + 88 ≤ q.toNat := fun x hx q h1 h2 => by
    have hap := hapo x hx
    unfold Apart at hap
    rw [t113]
    omega
  have hko : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ Lc ++ Ld ++ L1) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q ⟨x, hx, h1, h2⟩ =>
    hkept q ⟨x, by have := hs x hx; simp only [List.mem_append] at this ⊢; tauto, h1, h2⟩ (hout x (hs x hx) q h1 h2)
  -- the new block's words
  have hwN : ∀ x ∈ Sy.mem, Newest Sy.mem x = true := fun x hx => by
    rw [hws] at hx ⊢
    revert x
    decide
  have u : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 88 → ⟨7, o, 8, v⟩ ∈ Sy.mem →
      UsizeAt st'.data.dmem (off (g 113) o) (v.eval env).toNat :=
    fun ho hv => usize_w hm hb7 ho (hwN _ hv)
  obtain ⟨hsz, h48, hcases, hts0⟩ := hDc
  have hcap := u (o := 0) (v := .var 36) (by decide) (by rw [hws]; simp [clone2227W])
  rw [off, BitVec.add_zero] at hcap
  have hptr := u (o := 8) (v := .var 35) (by decide) (by rw [hws]; simp [clone2227W])
  have hlen := u (o := 16) (v := .var 36) (by decide) (by rw [hws]; simp [clone2227W])
  have hside := u (o := 24) (v := .var 1008) (by decide) (by rw [hws]; simp [clone2227W])
  have hoff := u (o := 32) (v := .var 1009) (by decide) (by rw [hws]; simp [clone2227W])
  have hkap := u (o := 40) (v := .var 1010) (by decide) (by rw [hws]; simp [clone2227W])
  have hrow := u (o := 48) (v := .var 1011) (by decide) (by rw [hws]; simp [clone2227W])
  have hc0 := u (o := 56) (v := .var 1004) (by decide) (by rw [hws]; simp [clone2227W])
  have hc1 := u (o := 64) (v := .var 1005) (by decide) (by rw [hws]; simp [clone2227W])
  have hc2 := u (o := 72) (v := .var 34) (by decide) (by rw [hws]; simp [clone2227W])
  have hon := hm.bytesAt_write hb7 (o := 80) (n := 1) (v := .un .trunc .W8 (.var 32)) (by decide) fun t ht => by
    have := List.all_eq_true.mp (hwN ⟨7, 80, 1, .un .trunc .W8 (.var 32)⟩ (by rw [hws]; simp [clone2227W])) t
      (List.mem_range.mpr ht)
    simpa using this
  rw [onto_trunc (lb := bs.getD (j + 1) default) h32] at hon
  have ev : ∀ n, env.vars n = g n := fun _ => rfl
  simp only [Sym.eval, ev] at hcap hptr hlen hside hoff hkap hrow hc0 hc1 hc2
  have hn64 : (bs.getD (j + 1) default).terms.size < 2 ^ 64 := by omega
  rw [h36, toNat_ofNat_lt hn64] at hcap hlen
  -- the clone's terms kept
  have hts : ∀ t (ht : t < (bs.getD (j + 1) default).terms.size),
      TermAt st'.data.dmem (off (g 35) (48 * t)) (bs.getD (j + 1) default).terms[t] := by
    refine termbuf_move hts0 fun o ho => hko (Y := Lc) (fun y hy => by simp [hy]) _ ?_
    rcases hcases with ⟨h0, -⟩ | ⟨-, hLc, -⟩
    · omega
    · have hx := hnw (g 35, 48 * (bs.getD (j + 1) default).terms.size) (by rw [hLc]; simp)
      unfold NoWrap at hx
      dsimp only at hx
      exact ⟨_, by rw [hLc]; exact List.mem_cons_self, by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
        by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have htp : g 35 ≠ 0 ∧ (g 35).toNat % 8 = 0 := by
    rcases hcases with ⟨-, -, h8⟩ | ⟨-, -, h0, h8⟩
    · rw [h8]; exact ⟨by decide, rfl⟩
    · exact ⟨h0, h8⟩
  have hlb : LeafBlockAt st'.data.dmem (g 113) (g 35) (bs.getD (j + 1) default) :=
    block_at hcap hptr hlen (Nat.le_refl _) h48 htp.1 htp.2 hts
      (by rw [f8] at hside; exact hside) (by rw [f9] at hoff; exact hoff) (by rw [f10] at hkap; exact hkap)
      (by rw [f11] at hrow; exact hrow)
      (fun q hq => by
        interval_cases q
        · rw [f4, toNat_ofNat_lt (limbW_lt _ _)] at hc0; exact hc0
        · rw [f5, toNat_ofNat_lt (limbW_lt _ _)] at hc1; exact hc1
        · rw [h34, toNat_ofNat_lt (limbW_lt _ _)] at hc2; exact hc2)
      hon
  -- `filled` with the clone
  have hfl : ((filledOf bs).take (j + 1)).length = j + 1 := by
    rw [List.length_take, filledOf_length]; omega
  have hF2 : FilledIn (Lf1 ++ Lc ++ Lf2) st'.data.dmem fp fcap ((filledOf bs).take (j + 2)) := by
    rw [filledOf_take_succ hj, hn]
    refine FilledIn.push hF (fun x hx => hnw x (hmf x hx)) (by rw [hfl]; exact hlt) (fun q hq hout' => ?_)
      (by rw [hfl, ← h113]; exact hlb) (by rw [hfl, ← h113]; exact hcap) (Nat.le_refl _) ?_ fun x hx => by
        simp only [List.mem_append] at hx ⊢
        tauto
    · exact hkept q (inBlk_sub hmf hq) (by rw [t113, ← hfl]; exact hout')
    · rcases hcases with ⟨h0, -⟩ | ⟨-, hLc, -⟩
      · exact .inl h0
      · exact .inr ⟨by rw [hLc]; simp, hapo (g 35, 48 * (bs.getD (j + 1) default).terms.size) (by rw [hLc]; simp)⟩
  refine ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Lc, Ld, Lf2, L1, rfl,
    GS'.keep (g' := g) hG (fun _ _ => rfl) (hko fun y hy => by simp [hy]), h12, hF2, h33.trans h62, hj, h13, h76,
    hD.keep (fun x hx => hnw x (by simp [hx])) (hko fun y hy => by simp [hy])⟩

/-- **The clone written, the delta without a buffer** (2227 to 1985): window `j` done. -/
theorem e2227_1985 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2227
      (BaseB rt S σ0 m0 a c2227 (Q2227 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2227 l2227_1985 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2227.envAt k g st.data) k st') (h0 : g 1002 = 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1985 (BaseB rt S σ0 m0 a c1985 (Q1985 bks i j))
      (gOf (sigmaOf c2227 c1985 lf.S) (c2227.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1985.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Lc, Ld, Lf2, L1, hL, hG, h12, hF, h33, hj, h13, h76, hD⟩ :=
    slot2227 h hS hA hs' hreg hq hl.1 (leafOk_edge_ws hok) hw hlim
  have hLd : Ld = [] := by
    rcases hD.2.2.1 with ⟨-, hd, -⟩ | ⟨hp, -⟩
    · exact hd
    · rw [h0] at hp; exact absurd hp (Nat.lt_irrefl 0)
  subst hLd
  set g' := gOf (sigmaOf c2227 c1985 lf.S) (c2227.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ gsG' ++ [1012, 1013, 1020, 1076, 1260, 1261], g' q = g q := keepG hσ _ (by decide)
  refine ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1 ++ Lc ++ Lf2, L1, by rw [hL]; simp only [List.append_nil],
    GS'.keep hG (fun q hq => hkp q (List.mem_append_left _ hq)) (fun _ _ => rfl), (hkp 1012 (by simp)).trans h12,
    by rw [hkp 1261 (by simp), hkp 1260 (by simp)]; exact hF, ?_, hj,
    by rw [hkp 1013 (by simp), hkp 1020 (by simp)]; exact h13, (hkp 1076 (by simp)).trans h76⟩
  rw [hg', hσ]
  show BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1) = _
  rw [add_eq, h33, ← BitVec.ofNat_add]

/-- **The clone written, the delta's buffer to free** (2227 to 2242). -/
theorem e2227_2242 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2227
      (BaseB rt S σ0 m0 a c2227 (Q2227 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2227 l2227_2242 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2227.envAt k g st.data) k st') (h0 : g 1002 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2242 (BaseB rt S σ0 m0 a c2242 (Q2242 bks i j))
      (gOf (sigmaOf c2227 c2242 lf.S) (c2227.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2242.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Lc, Ld, Lf2, L1, hL, hG, h12, hF, h33, hj, h13, h76, hD⟩ :=
    slot2227 h hS hA hs' hreg hq hl.1 (leafOk_edge_ws hok) hw hlim
  have hLd : Ld = [(g 31, 48 * (g 1002).toNat)] ∧ 0 < (g 1002).toNat := by
    rcases hD.2.2.1 with ⟨hp, -, -⟩ | ⟨hp, hd, -⟩
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [hp]; rfl)) h0
    · exact ⟨hd, hp⟩
  obtain ⟨hLd, hpos⟩ := hLd
  subst hLd
  set g' := gOf (sigmaOf c2227 c2242 lf.S) (c2227.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ gsG' ++ [31, 1002, 1012, 1013, 1020, 1076, 1260, 1261], g' q = g q := keepG hσ _ (by decide)
  set x := (g 31, 48 * (g 1002).toNat) with hx
  have hnx : x ∉ Lf1 ++ Lc := fun hm => by
    have hpr := hs'.2.2.1.1
    rw [hL, List.pairwise_append, List.pairwise_append, List.pairwise_append] at hpr
    have hap := hpr.1.1.2.2 x hm x List.mem_cons_self
    unfold Apart at hap
    dsimp only [x] at hap
    omega
  refine ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1 ++ Lc, Lf2, L1,
    by rw [hL, hkp 31 (by simp), hkp 1002 (by simp)]; simp only [List.append_assoc, List.cons_append,
        List.nil_append]; rfl,
    GS'.keep hG (fun q hq => hkp q (List.mem_append_left _ hq)) (fun _ _ => rfl), (hkp 1012 (by simp)).trans h12,
    by rw [hkp 1261 (by simp), hkp 1260 (by simp)]; exact hF, ?_, hj,
    by rw [hkp 1013 (by simp), hkp 1020 (by simp)]; exact h13, (hkp 1076 (by simp)).trans h76,
    by rw [hkp 31 (by simp), hkp 1002 (by simp)]; exact hnx⟩
  rw [hg', hσ]
  show BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1) = _
  rw [add_eq, h33, ← BitVec.ofNat_add]

/-- **`free` of the delta's terms' buffer** (2242 to 2243). -/
theorem e2242_2243 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2242
      (BaseB rt S σ0 m0 a c2242 (Q2242 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2242 l2242_2243 lf = true) {st1 : MachineState}
    (hl : lf.Holds (c2242.envAt k g st.data) k st1) (hstop : lf.stop = .call "free" 2243) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2243
      (BaseB rt S σ0 m0 a c2243 (Q2243 bks i j)) g' st2 (rtRel σ0.own)) st1 := by
  have hσ := leafOk_call_sigma rfl hok
  refine free_stepB (x := (g 31, 48 * (g 1002).toNat)) h hSr hfree hA (List.append_nil _).symm rfl hok hl hstop rfl
    rfl rfl rfl (List.append_nil _).symm (List.append_nil _).symm rfl (fun σ L hq => ?_)
    (hl.1.regs .rdi _ (leafOk_call_arg hok List.mem_cons_self)) ?_
  · obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L2, L1, hL, -⟩ := hq
    rw [hL]
    simp
  intro st2 σ σ' L hq hs2 hkeep
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L2, L1, hL, hG, h12, hF, h62, hj, h13, h76, hnm⟩ := hq
  have he : L.erase (g 31, 48 * (g 1002).toNat) = (Lf ++ L2) ++ L1 := by
    rw [hL, List.append_assoc, List.erase_append_right _ hnm, List.erase_append_left _ (by simp),
      List.erase_cons_head, List.append_assoc]
  rw [he] at hs2 hkeep ⊢
  simp only [CallB.ghosts]
  rw [hσ]
  have hg : ∀ q, gC [] [] [] (c2242.envAt k g st.data) st2.data q = g q := fun _ => rfl
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ (Lf ++ L2) ++ L1) → ∀ q, InBlk Y q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hkeep q (inBlk_sub hs hq)
  exact ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf ++ L2, L1, rfl,
    GS'.keep hG (fun q _ => hg q) (hup fun y hy => by simp [hy]), by rw [hg 1012]; exact h12,
    by
      rw [hg 1261, hg 1260]
      exact hF.keep (fun x hx => (hs2.2.2.1.2 x (List.mem_append_left _ hx)).2.1.2.1)
        (hup fun y hy => List.mem_append_left _ hy),
    by rw [hg 1262]; exact h62, hj, by rw [hg 1013, hg 1020]; exact h13, by rw [hg 1076]; exact h76⟩

/-- **Freed** (2243 to 1985). -/
theorem e2243_1985 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2243
      (BaseB rt S σ0 m0 a c2243 (Q2243 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2243 l2243_1985 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2243.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1985 (BaseB rt S σ0 m0 a c1985 (Q1985 bks i j))
      (gOf (sigmaOf c2243 c1985 lf.S) (c2243.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1985.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrs rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, hL, hG, h12, hF, h62, hj, h13, h76⟩ := hq
  have hg : ∀ q, gOf (sigmaOf c2243 c1985 lf.S) (c2243.envAt k g st.data) q = g q := fun q => by
    rw [gOf_sv hσ]; rfl
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  exact ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, hL,
    GS'.keep hG (fun q _ => hg q) (hup fun y hy => by rw [hL]; simp [hy]), by rw [hg 1012]; exact h12,
    by
      rw [hg 1261, hg 1260]
      exact hF.keep (fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1) (hup fun y hy => by rw [hL]; simp
          [hy]),
    by rw [hg 1262]; exact h62, hj, by rw [hg 1013, hg 1020]; exact h13, by rw [hg 1076]; exact h76⟩

/-- **The pair's blocks** (`c2169`): the delta or the clone, `filled` full or not. -/
theorem step_c2169 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2169
      (BaseB rt S σ0 m0 a c2169 (Q2169 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2217 (BaseB rt S σ0 m0 a c2217 (Q2217 bks i j)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2204 (BaseB rt S σ0 m0 a c2204 (Q2204 bks i j)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1971 (BaseB rt S σ0 m0 a c1971 (Q1971 bks i j)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2185
        (BaseB rt S σ0 m0 a c2185 (Q2185 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2169_ok
  rw [w2169] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3, h4⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2169 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e2169_2217 h hS hA h1 hl (c_and_eq (c_eq_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inl (e2169_2204 h hS hA h2 hl (c_nlt_t hl.2.1.2.1)
       (c_and_ne (c_eq_f hl.2.1.1))))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inr (.inl (e2169_1971 h hS hA h3 hl (c_ne_t hl.2.1.1)
       (c_nlt_f hl.2.1.2.1))))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inr (.inr (e2169_2185 h hS hA h4 hl (c_ne_f hl.2.1.1)
       (c_nlt_f hl.2.1.2.1))))⟩, trivial⟩

/-- **The clone's terms' `__rust_alloc`** (`c2204`). -/
theorem step_c2204 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr) {g : Nat →
        BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2204
      (BaseB rt S σ0 m0 a c2204 (Q2204 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2205
          (BaseB rt S σ0 m0 a c2205 (Q2205 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2204_ok
  rw [w2204] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2204 ⟨rfl, trivial⟩
    ⟨fun st' hl => e2204_2205 h hSr hral hA h1 hl rfl, trivial⟩

/-- **The clone's terms' buffer** (`c2205`): null a stop, else `memcpy`. -/
theorem step_c2205 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2205
      (BaseB rt S σ0 m0 a c2205 (Q2205 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2211
          (BaseB rt S σ0 m0 a c2211 (Q2211 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2205_ok
  rw [w2205] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  have h1' := h1
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1'
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2205 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h1'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, e2205_2211 h hS hA h2 hl (c_and_ne (c_eq_f hl.2.1.1))⟩), trivial⟩

/-- **`memcpy`** (`c2211`): after it, at 2212, or a stop. -/
theorem step_c2211 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hcpy : MemcpySpec Sr) {g : Nat →
        BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2211
      (BaseB rt S σ0 m0 a c2211 (Q2211 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => (∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2212
          (BaseB rt S σ0 m0 a c2212 (Q2212 bks i j)) g st (rtRel σ0.own)) ∨ AtStop
            st)
            st := by
  have hw := w2211_ok
  rw [w2211] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2211 ⟨rfl, trivial⟩
    ⟨fun st' hl => e2211_2212 h hSr hcpy hA h1 hl rfl, trivial⟩

/-- **The terms copied** (`c2212`). -/
theorem step_c2212 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2212
      (BaseB rt S σ0 m0 a c2212 (Q2212 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2217
          (BaseB rt S σ0 m0 a c2217 (Q2217 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2212_ok
  rw [w2212] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2212 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2212_2217 h hS hA h1 hl⟩, trivial⟩

/-- **The clone's terms** (`c2217`): room in `filled`, or `grow_one`. -/
theorem step_c2217 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2217
      (BaseB rt S σ0 m0 a c2217 (Q2217 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2224 (BaseB rt S σ0 m0 a c2224 (Q2224 bks i j)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2223
        (BaseB rt S σ0 m0 a c2223 (Q2223 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2217_ok
  rw [w2217] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2217 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e2217_2224 h hS hA h1 hl (c_ne_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr (e2217_2223 h hS hA h2 hl (c_ne_f hl.2.1.1))⟩, trivial⟩

/-- **`grow_one(&filled)`** (`c2223`): `filled` grown, or a stop. -/
theorem step_c2223 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hgrow : LeafBlockGrowOneSpec rt Sr) {g : Nat
        → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2223
      (BaseB rt S σ0 m0 a c2223 (Q2223 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => (∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2224
          (BaseB rt S σ0 m0 a c2224 (Q2224 bks i j)) g st (rtRel σ0.own)) ∨ AtStop
            st)
            st := by
  have hw := w2223_ok
  rw [w2223] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2223 ⟨rfl, trivial⟩
    ⟨fun st' hl => e2223_2224 h hSr hgrow hA h1 hl rfl, trivial⟩

/-- **Room in `filled`** (`c2224`): its slot. -/
theorem step_c2224 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2224
      (BaseB rt S σ0 m0 a c2224 (Q2224 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2227
          (BaseB rt S σ0 m0 a c2227 (Q2227 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2224_ok
  rw [w2224] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2224 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2224_2227 h hS hA h1 hl⟩, trivial⟩

/-- **`filled`'s slot** (`c2227`): the clone written; window `j` done, or the delta's terms to free. -/
theorem step_c2227 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2227
      (BaseB rt S σ0 m0 a c2227 (Q2227 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1985 (BaseB rt S σ0 m0 a c1985 (Q1985 bks i j)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2242
        (BaseB rt S σ0 m0 a c2242 (Q2242 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2227_ok
  rw [w2227] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2227 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e2227_1985 h hS hA h1 hl (c_eq_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr (e2227_2242 h hS hA h2 hl (c_eq_f hl.2.1.1))⟩, trivial⟩

/-- **`free` of the delta's terms** (`c2242`). -/
theorem step_c2242 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr) {g : Nat →
        BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2242
      (BaseB rt S σ0 m0 a c2242 (Q2242 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2243
          (BaseB rt S σ0 m0 a c2243 (Q2243 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2242_ok
  rw [w2242] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2242 ⟨rfl, trivial⟩
    ⟨fun st' hl => e2242_2243 h hSr hfree hA h1 hl rfl, trivial⟩

/-- **Freed** (`c2243`): window `j` done. -/
theorem step_c2243 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2243
      (BaseB rt S σ0 m0 a c2243 (Q2243 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1985
          (BaseB rt S σ0 m0 a c1985 (Q1985 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2243_ok
  rw [w2243] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2243 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2243_1985 h hS hA h1 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
