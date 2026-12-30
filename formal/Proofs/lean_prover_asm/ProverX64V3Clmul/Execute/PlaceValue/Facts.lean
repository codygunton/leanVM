module

public import ProverX64V3Clmul.Execute.PlaceValue.Glue

/-!
# `place_value` (x86-64): what each cut carries

The facts at each cut past the entry (each with the direction flag clear):

- `Pa`, after the first `malloc`: the copy's block (ghost 30) handed out, or a null pointer;
- `Pc`, at `memcpy`'s call: the block;
- `Py`, past `memcpy`: the block holds `prior`'s bytes (`priorBytes`);
- `Pb`, after the second `malloc`: the block holds the spliced bytes (`Spl`), the fills' ghosts are
  `placeFillsOf`'s (`Fills`), the result's block (ghost 31) handed out or a null pointer;
- `Pp`, past the null test: both blocks;
- `Pt`, before the epilogue: the result's block holds the spliced bytes, the result its words.

`Post` is `PlaceValueSpec`'s postcondition, `Q` the return or a stop. The fills: the ghosts the walk
from `bytesC` gives (`fillσ`) are `placeFillsOf`'s (`fills_eval`), through `fillsV`
(`placeFillsOf_eq`), from the copy's limbs (`load_limb`).
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt NotOwned LiveSwap)
open ProverX64V3Clmul.Execute.SegWalk (placedBytes LimbsAt)
open ProverX64V3Clmul.Hints (HandedAll)
open ProverAsm.Model.Execute (placeValue placeFillsOf byteMask)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Statement (AtAllocFailure allocFailureEntries)

@[expose] public section

/-- The fills the call returns. -/
abbrev Call.F (c : Call) : Vector UInt64 4 := placeFillsOf c.prior (2 * c.cc.val)

/-- The limbs of `prior`, as `placeFillsOf` reads them. -/
def limbsOf (prior : List (K × K)) : List UInt64 := prior.flatMap fun (a, b) ↦ [a.lane, b.lane]

/-- The fills `[fill_b, part_b, part_a, fill_a]` of a placed write at byte `2 c` of `n` cells of
limbs `L`. -/
def fillsV (c n : Nat) (L : Nat → UInt64) : Vector UInt64 4 :=
  #v[if 8 ≤ 2 * c then L (2 * c / 8 - 1) else 0,
    if 2 * c % 8 = 0 then 0 else L (2 * c / 8) &&& byteMask 0 (2 * c % 8),
    if (2 * c + 20) % 8 = 0 then 0
    else L ((2 * c + 20) / 8) &&& byteMask ((2 * c + 20) % 8) 8,
    if 2 * c + 20 ≤ 8 * (2 * n - 1) then L (2 * n - 1) else 0]

theorem fillsV_get (c n : Nat) (L : Nat → UInt64) :
    (fillsV c n L)[0] = (if 8 ≤ 2 * c then L (2 * c / 8 - 1) else 0) ∧
    (fillsV c n L)[1] = (if 2 * c % 8 = 0 then 0 else L (2 * c / 8) &&& byteMask 0 (2 * c % 8)) ∧
    (fillsV c n L)[2] = (if (2 * c + 20) % 8 = 0 then 0
      else L ((2 * c + 20) / 8) &&& byteMask ((2 * c + 20) % 8) 8) ∧
    (fillsV c n L)[3] = (if 2 * c + 20 ≤ 8 * (2 * n - 1) then L (2 * n - 1) else 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The fills' ghosts are `placeFillsOf`'s. -/
def Fills (c : Call) (g : Nat → BitVec 64) : Prop :=
  g 35 = c.F[0].toBitVec ∧ g 32 = c.F[1].toBitVec ∧ g 33 = c.F[2].toBitVec ∧ g 34 = c.F[3].toBitVec

/-- The `16 n` bytes at `a` are `prior`'s with the value at `2 c`. -/
def Spl (c : Call) (a : BitVec 64) (d : MachineData) : Prop :=
  ∀ i < c.blk, d.dmem.get? (a + BitVec.ofNat 64 i) = (spliced c.prior c.lanes (2 * c.cc.val))[i]?

/-- **`PlaceValueSpec`'s postcondition** of the call `c`. -/
def Post [Kraken.Labels] (c : Call) (m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (σ' : RtState) (hv : VecHdr), let ws := placeValue c.prior c.lanes c.cc
    RtPost c.rt c.T c.σ σ' (InRange (reg c.m0 .rdi) placedBytes) c.m0 m' ∧
    NotOwned σ' [(reg c.m0 .rdi, placedBytes)] ∧ VecHdrAt m'.dmem (reg c.m0 .rdi) hv ws.length ∧
    LimbsAt m'.dmem hv.ptr ws ∧
    (∀ i (hi : i < 4), WordAt m'.dmem (reg c.m0 .rdi + BitVec.ofNat 64 (24 + 8 * i)) 8
      (placeFillsOf c.prior (2 * c.cc.val))[i].toNat) ∧
    LiveSwap c.σ σ' [] (hv.block 16) ∧ HandedAll c.T c.σ σ' c.m0 m' (hv.block 16) ∧
    HoleKept c.m0 m'

/-- **The process ends at `raw_vec::handle_error`**, with a layout's alignment in RDI. -/
def Aborts [Kraken.Labels] (st : MachineState) : Prop := st.pc = Kraken.label! handleErrorLabel ∧ reg st.data .rdi ≠ 0

/-- The return `PlaceValueSpec` asks for, or an allocation failure. -/
def Q [Kraken.Labels] (c : Call) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ Post c st.data) ∨ c.E.Stp st ∧ Aborts st

/-- At the entry: the entry's state. -/
def Pe (c : Call) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0

variable [Kraken.Labels]

/-- After the first `malloc`. -/
structure Pa (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  rt : ∃ σ', (g 30 = 0 ∧ RtNow c σ' [] d) ∨ (g 30 ≠ 0 ∧ RtNow c σ' [(g 30, c.blk)] d)

/-- At `memcpy`'s call. -/
structure Pc (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  a0 : g 30 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 30, c.blk)] d

/-- Past `memcpy`. -/
structure Py (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  a0 : g 30 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 30, c.blk)] d
  bytes : ∀ i < c.blk, d.dmem.get? (g 30 + BitVec.ofNat 64 i) = (priorBytes c.prior)[i]?

/-- After the second `malloc`. -/
structure Pb (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  a0 : g 30 ≠ 0
  fills : Fills c g
  spl : Spl c (g 30) d
  rt : ∃ σ', (g 31 = 0 ∧ RtNow c σ' [(g 30, c.blk)] d) ∨
    (g 31 ≠ 0 ∧ RtNow c σ' [(g 31, c.blk), (g 30, c.blk)] d)

/-- Past the null test. -/
structure Pp (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  a0 : g 30 ≠ 0
  b0 : g 31 ≠ 0
  fills : Fills c g
  spl : Spl c (g 30) d
  rt : ∃ σ', RtNow c σ' [(g 31, c.blk), (g 30, c.blk)] d

/-- Before the epilogue. -/
structure Pt (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  a0 : g 30 ≠ 0
  b0 : g 31 ≠ 0
  spl : Spl c (g 31) d
  cap : WordAt d.dmem c.out 8 c.n
  ptr : WordAt d.dmem (c.out + 8#64) 8 (g 31).toNat
  len : WordAt d.dmem (c.out + 16#64) 8 c.n
  fills : ∀ i (hi : i < 4), WordAt d.dmem (c.out + BitVec.ofNat 64 (24 + 8 * i)) 8 c.F[i].toNat
  rt : ∃ σ', RtNow c σ' [(g 31, c.blk), (g 30, c.blk)] d

end

@[expose] public section

variable [Host]

/-- From a state: the return `PlaceValueSpec` asks for, or a stop. -/
def Goal (c : Call) (st : MachineState) : Prop := Eventually c.E.tr (Q c) st

end

public section

/-! ## Counts -/

theorem nOf_le (c : Fin 8) : 2 ≤ nOf c.val ∧ nOf c.val ≤ 3 := by
  obtain ⟨c, hc⟩ := c
  simp only [nOf]
  omega

/-! ## The limbs -/

theorem limbsOf_cons (a b : K) (prior : List (K × K)) :
    limbsOf ((a, b) :: prior) = a.lane :: b.lane :: limbsOf prior := by
  simp [limbsOf]

/-- Limbs `2 j` and `2 j + 1` are cell `j`'s. -/
theorem limbsOf_getD (prior : List (K × K)) {j : Nat} (hj : j < prior.length) :
    (limbsOf prior).getD (2 * j) 0 = prior[j].1.lane ∧
      (limbsOf prior).getD (2 * j + 1) 0 = prior[j].2.lane := by
  induction prior generalizing j with
  | nil => cases hj
  | cons p prior ih =>
    obtain ⟨a, b⟩ := p
    rw [limbsOf_cons]
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have := ih (j := j) (by simpa using hj)
      simp only [List.getElem_cons_succ]
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by omega]
      exact this

/-- **Byte `8 k + t` of `priorBytes`**: byte `t` of limb `k`. -/
theorem priorBytes_limb (prior : List (K × K)) {k t : Nat} (hk : k < 2 * prior.length) (ht : t < 8) :
    (priorBytes prior)[8 * k + t]? = some (Sym.byteOf ((limbsOf prior).getD k 0).toBitVec t) := by
  obtain ⟨j, o, ho, rfl⟩ : ∃ j o, o < 2 ∧ k = 2 * j + o := ⟨k / 2, k % 2, by omega, by omega⟩
  have hj : j < prior.length := by omega
  have h := priorBytes_getElem? prior hj (t := 8 * o + t) (by omega)
  rw [show 16 * j + (8 * o + t) = 8 * (2 * j + o) + t by omega] at h
  rw [h]
  obtain ⟨h0, h1⟩ := limbsOf_getD prior hj
  obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.add_zero, h0,
      show 8 * 0 + t = t by omega]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), h1, show 8 * 1 + t - 8 = t by omega]

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- **The executor's load** of the 8 bytes whose bytes are `x`'s. -/
theorem load_of_bytes {env : Env} {r o : Nat} {x : BitVec 64}
    (h : ∀ t < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (o + t)) = some (Sym.byteOf x t)) :
    env.load r o 8 = x := by
  rw [Env.load_of_bytesAt (bs := (List.range 8).map (Sym.byteOf x)) (by simp) fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, h i hi]
    simp]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have := x.isLt
  omega

omit [Kraken.Labels] in
/-- **A limb of the copy**: where region `r` holds `prior`'s bytes, its word `k` is limb `k`. -/
theorem load_limb {c : Call} {env : Env} {r : Nat}
    (h : ∀ i < c.blk, env.mem0.get? (env.base r + BitVec.ofNat 64 i) = (priorBytes c.prior)[i]?)
    (hl : c.prior.length = c.n) {k : Nat} (hk : k < 2 * c.n) :
    env.load r (8 * k) 8 = ((limbsOf c.prior).getD k 0).toBitVec :=
  load_of_bytes fun t ht ↦ by
    rw [h _ (by simp only [Call.blk]; omega), priorBytes_limb _ (by omega) ht]

end

/-! ## The fills -/

/-- **`placeFillsOf` at a cell**: the fills of `fillsV` of the limbs. -/
theorem placeFillsOf_eq (prior : List (K × K)) (c : Fin 8) (h : prior.length = nOf c.val) :
    placeFillsOf prior (2 * c.val) = fillsV c.val (nOf c.val) fun k ↦ (limbsOf prior).getD k 0 := by
  obtain ⟨c, hc⟩ := c
  dsimp only at h ⊢
  rcases prior with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨p3, rest⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h <;>
    interval_cases c <;> first | rfl | (simp only [nOf] at h; omega)

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem toBitVec_and_ofNat (x : UInt64) (m : Nat) :
    (x &&& UInt64.ofNat m).toBitVec = BitVec.ofNat 64 m &&& x.toBitVec := by
  rw [UInt64.toBitVec_and, BitVec.and_comm]
  rfl

omit [Kraken.Labels] in
/-- `byteMask lo hi` is the mask of the bytes `[lo, hi)` (`maskN`). -/
theorem byteMask_eq : ∀ lo < 9, ∀ hi < 9, lo ≤ hi → byteMask lo hi = UInt64.ofNat (maskN lo hi) := by
  decide

omit [Kraken.Labels] in
theorem and_byteMask (x : UInt64) {lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi ≤ 8) :
    (x &&& byteMask lo hi).toBitVec = BitVec.ofNat 64 (maskN lo hi) &&& x.toBitVec := by
  rw [byteMask_eq lo (by omega) hi (by omega) hlo, toBitVec_and_ofNat]

/-- **The fills' ghosts' values**: where region 12 holds `prior`'s bytes, the terms of `fillσ` are
`placeFillsOf`'s fills. -/
theorem fills_eval {c : Call} {env : Env}
    (h : ∀ i < c.blk, env.mem0.get? (env.base 12 + BitVec.ofNat 64 i) = (priorBytes c.prior)[i]?)
    (hl : c.prior.length = c.n) :
    (fillB c.cc.val).eval env = c.F[0].toBitVec ∧ (partB c.cc.val).eval env = c.F[1].toBitVec ∧
      (partA c.cc.val).eval env = c.F[2].toBitVec ∧ (fillA c.cc.val).eval env = c.F[3].toBitVec := by
  have hF : c.F = fillsV c.cc.val c.n fun k ↦ (limbsOf c.prior).getD k 0 :=
    placeFillsOf_eq c.prior c.cc hl
  have hc := c.cc.isLt
  have hn : nOf c.cc.val = (2 * c.cc.val + 35) / 16 := rfl
  have hn' : c.n = nOf c.cc.val := rfl
  have ld : ∀ k < 2 * c.n, env.load 12 (8 * k) 8 = ((limbsOf c.prior).getD k 0).toBitVec :=
    fun k hk ↦ load_limb h hl hk
  obtain ⟨e0, e1, e2, e3⟩ := fillsV_get c.cc.val c.n fun k ↦ (limbsOf c.prior).getD k 0
  rw [hF, e0, e1, e2, e3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fillB]
    by_cases h8 : 8 ≤ 2 * c.cc.val
    · simp only [h8, ↓reduceIte]
      exact ld _ (by omega)
    · simp only [h8, ↓reduceIte]
      rfl
  · simp only [partB]
    by_cases h8 : 2 * c.cc.val % 8 = 0
    · simp only [h8, ↓reduceIte]
      rfl
    · simp only [h8, ↓reduceIte]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [ld _ (by omega), and_byteMask _ (by omega) (by omega)]
  · simp only [partA]
    by_cases h8 : (2 * c.cc.val + 20) % 8 = 0
    · simp only [h8, ↓reduceIte]
      rfl
    · simp only [h8, ↓reduceIte]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [ld _ (by omega), and_byteMask _ (by omega) (by omega)]
  · simp only [fillA]
    by_cases h8 : 2 * c.cc.val + 20 ≤ 8 * (2 * c.n - 1)
    · simp only [h8, ↓reduceIte]
      exact ld _ (by omega)
    · simp only [h8, ↓reduceIte]
      rfl

end

end

/-! ## The steps' common facts -/

public section

section
variable [Kraken.Labels]

/-- The runtime at the entry. -/
theorem Entry.rtNow {c : Call} (he : Entry c) : RtNow c c.σ [] c.m0 :=
  ⟨⟨he.rt.2.1, he.rt.2.2.1, he.rt.2.2.2.2.1⟩, fun _ h => .inl h, rfl, (fun _ h => nomatch h),
    HoleKept.refl _, rfl, rfl⟩

/-- A pointer tested against null (`nz`). -/
theorem cond_nz {E : Env} {j : Nat} {b : Bool} (h : (nz j).eval E = b) :
    E.vars j = 0 ↔ b = true := by
  simp only [nz, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self] at h
  subst h
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => by simpa using h⟩

end

variable [Host]

/-- **A call of `handle_error`**: an allocation failure. -/
theorem handle_alloc {c : Call} (hE : c.E.Ok) {E : Env} {k : Nat} {st' : MachineState} {i : Nat}
    (hpc : Stop.Ok E k st' (.call handleErrorLabel i)) (hr : reg st'.data .rdi ≠ 0) : c.E.Stp st' ∧ Aborts st' :=
  ⟨hE.stop _ ⟨handleErrorLabel, by simp [allocFailureEntries, handleErrorLabel], hpc.1⟩ (.inr ⟨hpc.1, hr⟩), hpc.1, hr⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
