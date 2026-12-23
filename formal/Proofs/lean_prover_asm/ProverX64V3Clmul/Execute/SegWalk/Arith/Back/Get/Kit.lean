module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Proof

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the cuts' facts

The piece's model (`kc`, `s1`, `vk`, `s2`, `vc`), its end (`TG`, `GetSpec`'s), the facts at each
cut (`QKE` to `QXI`) and the ghosts they keep beside `ObsAB.PC.Gh`: `a`'s state code (64), `ac`
(58), `k` (75), `k`'s lanes (80 to 82), `c`'s (83 to 85). And what every leaf needs: its memory
(`leaf_mem`, `leaf_back`), its registers (`leaf_regs`), the frame's words at a cut (`known_word`),
the entry (`entry_KE`) and the exits (`to_zero`, `exitI`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt known_of_wordAt
  toNat_ofNat_of_wordAt)
open LeanVM.Parameters
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)
open ObsAB hiding jt panicI low8_merge call_keep wr_ev wr_ab

@[expose] public section

/-! ## The model -/

/-- `get(k)`'s cell. -/
abbrev kc (r : PC) (ha : Bool) : Nat := cellK ha r.aa r.ab

/-- The machine after `get(k)`. -/
abbrev s1 (r : PC) (ha : Bool) : SegMem GPow := (r.s.observe (kc r ha)).2

/-- `k`'s word. -/
abbrev vk (r : PC) (ha : Bool) : E := (r.s.observe (kc r ha)).1.word

/-- The machine after `get(c)`. -/
abbrev s2 (r : PC) (ha : Bool) : SegMem GPow := ((s1 r ha).observe r.ac).2

/-- `c`'s word. -/
abbrev vc (r : PC) (ha : Bool) : E := ((s1 r ha).observe r.ac).1.word

/-- **`GetSpec`'s end**. -/
def TG [Host] (k : Nat) (r : PC) (ha : Bool) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 10497) ∧ vk r ha = 0 ∧ ZeroPre r.c r.ac (s1 r ha) st.data) ∨
  (st.pc = Host.addrOf (k + 8641) ∧ vk r ha ≠ 0 ∧
    InvPre r.c r.aa r.ab r.ac (s2 r ha) ha (vk r ha) (vc r ha) st.data) ∨
  AtStop st

/-! ## The ghosts -/

/-- `a`'s state code in ghost 64's low byte (`2` iff `a` is written), `ac` in ghost 58. -/
def GX0 (r : PC) (ha : Bool) (g : Nat → BitVec 64) : Prop :=
  ((g 64).toNat % 256 = 2 ↔ ha = true) ∧ g 58 = BitVec.ofNat 64 r.ac

/-- And `k` in ghost 75. -/
def GXK (r : PC) (ha : Bool) (g : Nat → BitVec 64) : Prop :=
  GX0 r ha g ∧ g 75 = BitVec.ofNat 64 (kc r ha)

/-- A word's lanes in the ghosts `i`, `i + 1`, `i + 2`. -/
def GXL (v : E) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g i = v.c0.lane.toBitVec ∧ g (i + 1) = v.c1.lane.toBitVec ∧ g (i + 2) = v.c2.lane.toBitVec

/-- `get(c)`'s: `GX0`, `k`'s word in 80 to 82, not zero. -/
def GXC (r : PC) (ha : Bool) (g : Nat → BitVec 64) : Prop :=
  GX0 r ha g ∧ GXL (vk r ha) 80 g ∧ vk r ha ≠ 0

/-! ## `get(k)`'s cuts -/

section
variable [Kraken.Labels] (r : PC) (ha : Bool) (g : Nat → BitVec 64) (d : MachineData)

/-- At `KE` (7713, `get(k)`'s entry). -/
def QKE : Prop := r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ GX0 r ha g

/-- At `KO` (7725): `k` in the first own range, its page in range, region 2 its slot. -/
def QKO : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own (kc r ha) = true ∧ kc r ha / 65536 < r.c.n ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (kc r ha / 65536)) ∧ GXK r ha g

/-- At `KC` (7730): `k` in the first own range, region 2 its cell. -/
def QKC : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own (kc r ha) = true ∧ kc r ha / 65536 < r.c.n ∧
    g 63 = cellAddr r.c.pg (kc r ha) ∧ GXK r ha g

/-- At `KA` (7737): `k` outside the first own range. -/
def QKA : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ inRange r.s.seg.own.1 (kc r ha) = false ∧ GXK r ha g

/-- At `KS` (7755): `k` in the second own range, its page in range, region 2 its slot, R14B `0`. -/
def QKS : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own (kc r ha) = true ∧ kc r ha / 65536 < r.c.n ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (kc r ha / 65536)) ∧ low .W8 (g 65) = 0#8 ∧ GXK r ha g

/-- At `KR` (7749, after `over(k)`). -/
def QKR : Prop :=
  QO r r.s (kc r ha) g d ∧ low .W8 (g 65) = 1#8 ∧ r.s.own (kc r ha) = false ∧ GXK r ha g

/-- At `KV` (7760): the cell. -/
def QKV : Prop := QC r r.s (kc r ha) g d ∧ GXK r ha g

/-- At `KG0` (7793): the event's push, `k`'s lanes in 80 to 82. -/
def QKG0 : Prop :=
  QE r (r.s.slot (kc r ha)).2 g d ∧ GXK r ha g ∧ GXL (r.s.slot (kc r ha)).1.word 80 g

/-- At `KGS` (7798): the event's slot. -/
def QKGS : Prop :=
  QS r (r.s.slot (kc r ha)).2 g d ∧ GXK r ha g ∧ GXL (r.s.slot (kc r ha)).1.word 80 g

/-- At `KZ` (7808): `k` observed, its lanes in 80 to 82 (R13, RDX, R14). -/
def QKZ : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s1 r ha) d ∧ GX0 r ha g ∧ GXL (vk r ha) 80 g

/-! ## `get(c)`'s cuts -/

/-- At `CE` (8551, `get(c)`'s entry). -/
def QCE : Prop := r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s1 r ha) d ∧ GXC r ha g

/-- At `CO` (8562). -/
def QCO : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s1 r ha) d ∧ (s1 r ha).own r.ac = true ∧
    r.ac / 65536 < r.c.n ∧ g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / 65536)) ∧ GXC r ha g

/-- At `CC` (8566). -/
def QCC : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s1 r ha) d ∧ (s1 r ha).own r.ac = true ∧
    r.ac / 65536 < r.c.n ∧ g 63 = cellAddr r.c.pg r.ac ∧ GXC r ha g

/-- At `CT` (8573). -/
def QCT : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s1 r ha) d ∧ inRange (s1 r ha).seg.own.1 r.ac = false ∧
    GXC r ha g

/-- At `CS` (8589). -/
def QCS : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s1 r ha) d ∧ (s1 r ha).own r.ac = true ∧
    r.ac / 65536 < r.c.n ∧ g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / 65536)) ∧
    low .W8 (g 65) = 0#8 ∧ GXC r ha g

/-- At `CR` (8583). -/
def QCR : Prop :=
  QO r (s1 r ha) r.ac g d ∧ low .W8 (g 65) = 1#8 ∧ (s1 r ha).own r.ac = false ∧ GXC r ha g

/-- At `CV` (8593). -/
def QCV : Prop := QC r (s1 r ha) r.ac g d ∧ GXC r ha g

/-- At `CG0` (8625). -/
def QCG0 : Prop :=
  QE r ((s1 r ha).slot r.ac).2 g d ∧ GXC r ha g ∧ GXL ((s1 r ha).slot r.ac).1.word 83 g

/-- At `CGS` (8630). -/
def QCGS : Prop :=
  QS r ((s1 r ha).slot r.ac).2 g d ∧ GXC r ha g ∧ GXL ((s1 r ha).slot r.ac).1.word 83 g

/-- At `XI` (8641, the quotient's entry). -/
def QXI : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s2 r ha) d ∧ GXC r ha g ∧ GXL (vc r ha) 83 g

end

/-- **The entry's ghosts**: `PC.gE`, RDX in ghost 64, `ac` in ghost 58. -/
def gK [Kraken.Labels] (r : PC) (j : Nat) : BitVec 64 :=
  if j = 64 then reg r.m .rdx else if j = 58 then BitVec.ofNat 64 r.ac else r.gE j

end

public section

/-! ## The ghosts kept -/

section
variable {r : PC} {ha : Bool} {g g' : Nat → BitVec 64}

theorem GX0.of (h : GX0 r ha g) (h64 : g' 64 = g 64) (h58 : g' 58 = g 58) : GX0 r ha g' := by
  unfold GX0 at *; rw [h64, h58]; exact h

theorem GXK.of (h : GXK r ha g) (h64 : g' 64 = g 64) (h58 : g' 58 = g 58) (h75 : g' 75 = g 75) :
    GXK r ha g' :=
  ⟨h.1.of h64 h58, by rw [h75]; exact h.2⟩

theorem GXL.of {v : E} {i : Nat} (h : GXL v i g) (h0 : g' i = g i) (h1 : g' (i + 1) = g (i + 1))
    (h2 : g' (i + 2) = g (i + 2)) : GXL v i g' :=
  ⟨h0.trans h.1, h1.trans h.2.1, h2.trans h.2.2⟩

theorem GXC.of (h : GXC r ha g) (h64 : g' 64 = g 64) (h58 : g' 58 = g 58) (h80 : g' 80 = g 80)
    (h81 : g' 81 = g 81) (h82 : g' 82 = g 82) : GXC r ha g' :=
  ⟨h.1.of h64 h58, h.2.1.of h80 h81 h82, h.2.2⟩

end

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem byte0_toNat (x : BitVec 64) : (Sym.byteOf x 0).toNat = x.toNat % 256 := by
  simp [Sym.byteOf]

/-- **`k`, `cmovel`'s choice**: `a` if `a` is written, else `b`. -/
theorem kSel_eval {r : PC} {ha : Bool} (h64 : (env.vars 64).toNat % 256 = 2 ↔ ha = true)
    (h12 : Lo32 (env.vars 12) r.aa) (h7 : Lo32 (env.vars 7) r.ab) :
    kSel.eval env = BitVec.ofNat 64 (kc r ha) := by
  have hc : (SBool.cmp .eq .W8 (.var 64) (.lit 2)).eval env = ha := by
    show (low .W8 (env.vars 64) == low .W8 (BitVec.ofNat 64 2)) = ha
    apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, ← h64, mod256_low]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  show (if (SBool.cmp .eq .W8 (.var 64) (.lit 2)).eval env then (lo32 12).eval env
    else (lo32 7).eval env) = _
  rw [hc]
  cases ha
  · exact trunc32_eval h7
  · exact trunc32_eval h12

/-- **The page table's slot** of a cell `c` (`e`'s value), the page table loaded. -/
theorem slotAt_eval {e : Sym} {c : Nat} {pt : BitVec 64} (he : e.eval env = BitVec.ofNat 64 c)
    (hc : c < 2 ^ 32) (hL : (Sym.load 1 72 8).eval env = pt) :
    (slotAt (pageOf e)).eval env = pt + BitVec.ofNat 64 (8 * (c / 65536)) := by
  have hp : (pageOf e).eval env = BitVec.ofNat 64 (c / 65536) := by
    show BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (e.eval env)) (BitVec.ofNat 64 16) = _
    rw [he, trunc32 hc, shr16 hc, pageCells_eq]
  unfold slotAt
  rw [eval_mkAdd64, eval_mkAdd64, eval_mkBin, hL, hp]
  have e8 : BinOp.apply .mul .W64 (BitVec.ofNat 64 (c / 65536)) ((Sym.lit 8).eval env) =
      BitVec.ofNat 64 (8 * (c / 65536)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    omega
  rw [e8]
  show _ + BitVec.ofNat 64 0 = _
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **`k`'s offset in its page** `32 (c % 2^16)`. -/
theorem offK_eval {c : Nat} (h : env.vars 75 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    offK.eval env = BitVec.ofNat 64 (32 * (c % 65536)) := by
  show BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (UnOp.apply .trunc .W32 (env.vars 75)))
    (BitVec.ofNat 64 5) = _
  rw [h, trunc32 hc, off32, pageCells_eq]
  rfl

end

variable [Host] {k : Nat} {r : PC} {ha : Bool} {A B : Cut2}
  {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

/-- **`k`'s cell's aliases** (`cellKAl`), region 2 at the cell. -/
theorem cellKAl_alias {c : Nat} {g' : Nat → BitVec 64} {d : MachineData} {ptr : BitVec 64}
    (hB : B.aliases = cellKAl) (hrs : B.rs = rsFS ++ cellR)
    (h75 : g' 75 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) (hp : g' 71 = ptr)
    (h63 : g' 63 = ptr + BitVec.ofNat 64 (32 * (c % 65536))) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 +
      BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [hB, cellKAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hv : (B.envAt k g' d).vars 75 = BitVec.ofNat 64 c := h75
  rcases hq with rfl | rfl <;> dsimp only <;>
    rw [base2 hrs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h63]
  · rw [eval_mkAdd64, offK_eval hv hc]
    exact congrArg (· + _) hp
  · rw [eval_mkAdd64, eval_mkBin, offK_eval hv hc]
    show _ + BinOp.apply .mul .W64 _ (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one]
    exact congrArg (· + _) hp

/-! ## A leaf -/

omit [Host] in
theorem edgeOk2_writes {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- **A leaf's registers**: RSP `R`, the direction flag, R12, RBP, R15 the cut's. -/
theorem leaf_regs (hA : AtP k r A Q g st) {more : List (Nat × Nat)} (hAk : CutOk A more)
    (hg : r.Gh g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (h12 : S.reg .r12 = some (.var 12))
    (hbp : S.reg .rbp = some (.var 7)) (h15 : S.reg .r15 = some (.var 15)) :
    rspOf st1.data = r.c.R ∧ st1.data.df = st.data.df ∧ reg st1.data .r12 = reg st.data .r12 ∧
      reg st1.data .rbp = reg st.data .rbp ∧ reg st1.data .r15 = reg st.data .r15 :=
  ⟨leaf_rsp hAk.rs hg hm hrsp, hm.df,
    (hm.regs .r12 _ h12).trans ((hA.fixed.regs .r12).trans (hA.reg_eq hAk.r12).symm),
    (hm.regs .rbp _ hbp).trans ((hA.fixed.regs .rbp).trans (hA.reg_eq hAk.rbp).symm),
    (hm.regs .r15 _ h15).trans ((hA.fixed.regs .r15).trans (hA.reg_eq hAk.r15).symm)⟩

/-- **A leaf's memory**, its writes in the frame's `backW` and the abandoned flag. -/
theorem leaf_mem (P : r.Pre) (hA : AtP k r A Q g st) {more : List (Nat × Nat)}
    (hAk : CutOk A more) (hg : r.Gh g) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ FrLim q) ∨ q = (1, 264, 265)) :
    SameOutside st.data.dmem st1.data.dmem fun p ↦ backW r.c p ∨ InRange (r.c.sa + 264#64) 1 p := by
  intro p hp
  refine leaf_same hA hm hw p fun h ↦ hp ?_
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
  rcases hl q hq with hf | rfl
  · exact .inl (lim_backW P hg hAk.rs (lim := [q])
      (fun q' hq' ↦ by rw [List.mem_singleton.1 hq']; exact hf)
      ⟨q, List.mem_singleton_self _, b, n, hb, h1, h2⟩)
  · exact .inr (inLim_one (q := 1) (lo := 264) (hi := 265) (reg1 hAk.rs hg) (hA.wf.noWrap 1 _ _ (reg1 hAk.rs hg)) (by decide)
      (by decide) ⟨_, List.mem_singleton_self _, b, n, hb, h1, h2⟩)

/-- **A leaf's memory**, its writes in the frame's `backW` alone. -/
theorem leaf_back (P : r.Pre) (hA : AtP k r A Q g st) {more : List (Nat × Nat)}
    (hAk : CutOk A more) (hg : r.Gh g) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ FrLim q) :
    SameOutside st.data.dmem st1.data.dmem (backW r.c) :=
  fun p hp ↦ leaf_same hA hm hw p fun h ↦ hp (lim_backW P hg hAk.rs hl h)

/-- **A leaf at a cut over the frame and the segment**, no aliases: the facts `Q'` given the
leaf's RSP, direction flag and registers. -/
theorem AtP.plain (hA : AtP k r A Q g st) {more : List (Nat × Nat)} (hAk : CutOk A more)
    (hBk : CutOk B []) (hal : B.aliases = []) (hg : r.Gh g)
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 2 S lim = true)
    (hσ : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none)
    (hQ : r.Gh (gOf σ (A.envAt k g st.data)) → rspOf st1.data = r.c.R →
      st1.data.df = st.data.df → reg st1.data .r12 = reg st.data .r12 →
      reg st1.data .rbp = reg st.data .rbp → reg st1.data .r15 = reg st.data .r15 →
      Q' (gOf σ (A.envAt k g st.data)) st1.data) :
    AtP k r B Q' (gOf σ (A.envAt k g st.data)) st1 :=
  AtP.step hA hm hpc hok hAk hBk (fresh_le (by rw [hBk.rs]; decide)) (no_alias hal)
    (gh_of hg hσ) (hQ (gh_of hg hσ))

/-! ## A cut's frame words -/

/-- **A frame word at a cut**, `R + o`. -/
theorem known_word (hA : AtP k r B Q g st) {more : List (Nat × Nat)} (hBk : CutOk B more)
    (hg : r.Gh g) {o j : Nat} (hw : ⟨0, o + 8, 8, .var j⟩ ∈ B.S.known) :
    WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) 8 (g j).toNat := by
  refine wordAt_of_digits (lt_of_lt_of_eq (g j).isLt (by norm_num)) fun i hi ↦ ?_
  have h := hA.m.known _ hw i hi
  rw [PC.base0 hBk.rs hg, FrameAddress.sub8_add r.c.R (o + 8 + i) (by omega),
    show o + 8 + i - 8 = o + i by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    show (B.envAt k g st.data).mem0 = st.data.dmem from rfl] at h
  rw [h, Sym.byteOf, Nat.pow_mul]
  rfl

/-- **`a`'s state code at a cut**, `64(%rsp)`'s byte, ghost 64's low byte. -/
theorem known_code (hA : AtP k r B Q g st) {more : List (Nat × Nat)} (hBk : CutOk B more)
    (hg : r.Gh g) (hw : ⟨0, 72, 1, .var 64⟩ ∈ B.S.known) :
    WordAt st.data.dmem (r.c.R + 64#64) 1 ((g 64).toNat % 256) := by
  have hb := hA.m.known _ hw 0 (by decide)
  rw [PC.base0 hBk.rs hg] at hb
  rw [show r.c.R - 8#64 + BitVec.ofNat 64 (72 + 0) = r.c.R + 64#64 from
    FrameAddress.sub8_add _ _ (by decide)] at hb
  have := wordAt1_of hb
  rwa [byte0_toNat] at this

/-! ## The entry -/

omit [Host] in
theorem gK_eq [Kraken.Labels] (r : PC) {j : Nat} (h1 : j ≠ 64) (h2 : j ≠ 58) : gK r j = r.gE j := by
  simp [gK, h1, h2]

theorem gK_gh (P : r.Pre) : r.Gh (gK r) where
  base := (gK_eq r (j := 17) (by decide) (by decide)).trans (PC.gE_gh P).base
  sa := (gK_eq r (j := 20) (by decide) (by decide)).trans (PC.gE_gh P).sa
  aa := (gK_eq r (j := 56) (by decide) (by decide)).trans (PC.gE_gh P).aa
  ab := (gK_eq r (j := 57) (by decide) (by decide)).trans (PC.gE_gh P).ab
  al := P.pre.align

theorem gK_fixed (P : r.Pre) : Fixed r.m0 8 (gK r) where
  regs q := by
    have : q.idx < 18 := by cases q <;> decide
    rw [gK_eq r (j := q.idx) (by omega) (by omega)]
    exact (PC.gE_fixed P).regs q
  ret := (gK_eq r (j := 16) (by decide) (by decide)).trans (PC.gE_fixed P).ret
  base := by rw [gK_eq r (j := 17) (by decide) (by decide)]; exact (PC.gE_fixed P).base

omit [Host] in
theorem u8_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.toNat_inj.1
  simp

/-- **The entry is at `KE`** (7713) under `KPre`. -/
theorem entry_KE (P : r.Pre) (hK : KPre r.c r.aa r.ab r.ac r.s ha r.m) :
    AtP k r KE (QKE r ha) (gK r) ⟨r.m, Host.addrOf (k + KE.i)⟩ := by
  have hg := gK_gh P
  have hfx := gK_fixed P
  obtain ⟨b, hW, hdl, hb2⟩ := hK.code
  have hrs : KE.rs = rsFS ++ [] := rfl
  have b0 := PC.base0 (k := k) hrs hg (d := r.m)
  have b1 := PC.base1 (k := k) hrs hg (d := r.m)
  have h64 : gK r 64 = reg r.m .rdx := by simp [gK]
  have h58 : gK r 58 = BitVec.ofNat 64 r.ac := by simp [gK]
  refine AtP.mk rfl hfx (PC.entry_wf P rfl hg) ?_ ⟨hg, P.pre.toMulMid, ?_, h58⟩
  · have hregs : KE.regs =
        (.rsp, .ptr 0 8) :: (.r10, .ptr 1 0) :: (.rdx, .var 64) :: keepR ++ [(.r15, .var 15)] := rfl
    have hws : KE.words = eWG := rfl
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
      (fun p hp ↦ by rw [show KE.labels = [] from rfl] at hp; cases hp)
      (fun p hp ↦ by rw [show KE.aliases = [] from rfl] at hp; cases hp)
      (fun p hp ↦ by rw [show KE.vregs = [] from rfl] at hp; cases hp)
      (fun p hp ↦ by rw [show KE.bounds = [] from rfl] at hp; cases hp)
    · rw [hregs] at hp
      simp only [keepR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show rspOf r.m = (KE.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
        rw [b0, P.pre.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show reg r.m .r10 = (KE.envAt k _ r.m).base 1 + BitVec.ofInt 64 0
        rw [b1, P.pre.r10]; exact (BitVec.add_zero _).symm
      · exact h64.symm
      · exact (hfx.regs .r12).symm
      · exact (hfx.regs .rbp).symm
      · exact (hfx.regs .r15).symm
    · rw [hws] at hw
      simp only [eWG, eW, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      change r.m.dmem.get? ((KE.envAt k _ r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (KE.envAt k _ r.m)) i)
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
      · refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.pre.segW)) ?_ i hi
        show ((KE.envAt k _ r.m).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · exact known_of_wordAt (FrameAddress.frameW P.pre.aaW)
          (by show (gK r 56).toNat = _; rw [hg.aa]
              exact toNat_ofNat_of_wordAt P.pre.aaW le_rfl) i hi
      · exact known_of_wordAt (FrameAddress.frameW P.pre.abW)
          (by show (gK r 57).toNat = _; rw [hg.ab]
              exact toNat_ofNat_of_wordAt P.pre.abW le_rfl) i hi
      · obtain rfl : i = 0 := by omega
        refine (known_of_wordAt (FrameAddress.frameW hW) (x := BitVec.ofNat 64 b)
          (toNat_ofNat_of_wordAt hW (by decide)) 0 (by decide)).trans ?_
        show some (Sym.byteOf (BitVec.ofNat 64 b) 0) = some (Sym.byteOf (gK r 64) 0)
        simp only [Sym.byteOf, h64, ← hdl, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), u8_mod]
      · exact known_of_wordAt (FrameAddress.frameW P.pre.acW48)
          (by show (gK r 58).toNat = _; rw [h58]
              exact toNat_ofNat_of_wordAt P.pre.acW48 le_rfl) i hi
      · exact known_of_wordAt (FrameAddress.frameW P.pre.acW)
          (by show (gK r 58).toNat = _; rw [h58]
              exact toNat_ofNat_of_wordAt P.pre.acW le_rfl) i hi
  · rw [h64, hdl]; exact hb2

/-! ## The exits -/

/-- **The zero's path** (10497), `k`'s word zero: `ZeroPre`. -/
theorem to_zero (hA : AtP k r A Q g st) {more : List (Nat × Nat)} (hAk : CutOk A more)
    (hg : r.Gh g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + 10497))
    (hS : S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r12 = some (.var 12) ∧
      S.reg .rbp = some (.var 7) ∧ S.reg .r15 = some (.var 15)) (hz : vk r ha = 0)
    (hQ : rspOf st1.data = r.c.R → st1.data.df = st.data.df →
      reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
      reg st1.data .r15 = reg st.data .r15 → MulMid r.c r.aa r.ab r.ac (s1 r ha) st1.data) :
    Eventually (step1 Host.exe) (TG k r ha) st1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := leaf_regs hA hAk hg hm hS.1 hS.2.1 hS.2.2.1 hS.2.2.2
  exact .done _ (.inl ⟨hpc, hz, ⟨(hQ h1 h2 h3 h4 h5).toMid⟩⟩)

/-- **The bounds panic** from a cut of the piece's. -/
theorem panic_get (hp : Placed ProverX64V3Clmul.Execute.SegmentsSegment.code k)
    (hA : AtP k r A Q g st) {more : List (Nat × Nat)} (hAk : CutOk A more) (hg : r.Gh g)
    {s0 : SegMem GPow} (M : MulMid r.c r.aa r.ab r.ac s0 st.data)
    (hm : Match (A.envAt k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hpc : st1.pc = Host.addrOf (k + panicAt)) :
    Eventually (step1 Host.exe) (TG k r ha) st1 := by
  obtain ⟨σ1, h1, tb1, -, hF⟩ := M.held
  exact (panic_leaf hp hA hAk.rs hg hF.mapped hF.noWrap hm hrsp hpc).mono
    fun _ h ↦ .inr (.inr h)

/-- **At `XI`**: `InvPre`. -/
theorem exitI (hA : AtP k r XI (QXI r ha) g st) : TG k r ha st := by
  obtain ⟨hg, M, ⟨hX0, hL, hne⟩, hC⟩ := hA.p
  obtain ⟨h13, h14, w1, w2, w3, w4, wc⟩ := XI_facts
  have lane : ∀ (j : Nat) (u : UInt64), g j = u.toBitVec → (g j).toNat = u.toNat :=
    fun j u h ↦ by rw [h]; rfl
  refine .inr (.inl ⟨hA.pc, hne, { M with
    k0 := (hA.m.regs .r13 _ h13).trans hL.1
    k1 := by
      have := known_word hA XI_ok hg w1
      rwa [lane 81 _ hL.2.1] at this
    k2 := (hA.m.regs .r14 _ h14).trans hL.2.2
    vcW := ⟨by have := known_word hA XI_ok hg w2; rwa [lane 83 _ hC.1] at this,
      by have := known_word hA XI_ok hg w3; rwa [lane 84 _ hC.2.1] at this,
      by have := known_word hA XI_ok hg w4; rwa [lane 85 _ hC.2.2] at this⟩
    code := ⟨_, known_code hA XI_ok hg wc, hX0.1⟩ }⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
