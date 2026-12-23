module

public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.ReplaceLow
public import ProverX64V3Clmul.Pool.Basic

/-!
# A walk's loop, from the machine to the symbolic executor and back (x86-64)

`walk::<Mem>` and `walk::<Segment>` run their loops on locals in a frame, and each piece of a loop
walks the code (`sym_walk`, `walk_then`) in the environment of the machine at the piece's start.
Its first regions are the loop's fixed ones (`fixed`: the frame from `R - 8`, a callee's return
slot, then the objects), then the piece's own (`ex`). This module is generic over the loop: its
lemmas take the fixed regions as a list.

- `env`, `state`: the environment and the symbolic state at a piece's start, RSP `.ptr 0 8`.
- `env_wf`: the environment is well formed, given the regions' facts.
- `env_match`: the machine matches `state`, given the registers', words' and aliases' facts.
- Agreement: a word, a `Vec`'s element, a stream stay where memory agrees on their bytes.
-/

namespace ProverX64V3Clmul.Execute.LoopEnv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (inRange_off inRange_off0 inRange_sub WordAt.of_agreeIn)

@[expose] public section

/-! ## The environment and the symbolic state -/

/-- **A piece's environment** at `m`: the fixed regions, then `ex`; `ro` the read-only regions,
`ret` the return address of the walk's calls. -/
def env [Kraken.Labels] (m : MachineData) (fixed ex : List Region) (ro : List Nat)
    (ret : BitVec 64) : Env :=
  { Env.ofMachine m (fixed ++ ex) (ret := ret) with roRegions := ro }

/-- **A piece's symbolic state at its start**: the fixed regions' sizes `sizes`, then `ex`; RSP
`.ptr 0 8` and the registers `regs`; the loop's words `ws0` and the piece's `ws`; the aliases `al`;
`ro` the read-only regions; the label regions `labs`; the bounds `bd`. -/
def state (sizes : List Nat) (ws0 : List Write) (ex : List Nat) (ro : List Nat)
    (regs : List (Reg64 × Sym)) (ws : List Write) (al : List (Sym × Nat × Int) := [])
    (labs : List (Label × Nat) := []) (bd : List (Sym × Nat) := []) : SState :=
  { initRo ro (sizes ++ ex) ((.rsp, .ptr 0 8) :: regs) labs bd al with known := ws0 ++ ws }

theorem regionsOk_snd : ∀ l : List (BitVec 64 × Nat), RegionsOk (l.map (·.2)) l
  | [] => trivial
  | _ :: l => ⟨rfl, regionsOk_snd l⟩

theorem allOf_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, allOf_forall fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

section
variable [Kraken.Labels] {m : MachineData} {fixed ex : List Region} {ro : List Nat}
  {ret : BitVec 64}

/-- A fixed region is the environment's. -/
theorem env_fixed {j : Nat} {r : Region} (hj : fixed[j]? = some r) :
    (env m fixed ex ro ret).regions[j]? = some r := by
  change (fixed ++ ex)[j]? = some r
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, hj]

/-- A fixed region's base. -/
theorem env_base {j : Nat} {r : Region} (hj : fixed[j]? = some r) :
    (env m fixed ex ro ret).base j = r.1 :=
  Env.base_eq (env_fixed hj)

/-- A pointer into a fixed region. -/
theorem env_ptr {j : Nat} {r : Region} (hj : fixed[j]? = some r) (o : Nat) :
    (Sym.ptr j (o : Int)).eval (env m fixed ex ro ret) = r.1 + BitVec.ofNat 64 o :=
  eval_ptr (env_fixed hj) o

/-- **The environment is well formed**: the fixed regions mapped, not wrapping and pairwise
apart; the extra ones mapped, not wrapping, apart from the fixed ones, and apart from each other
unless both are read-only (indices `fixed.length + j`). -/
theorem env_wf (hfix : ∀ r ∈ fixed, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2)
    (hfap : ∀ (i j : Nat) (a b : Region), i ≠ j → fixed[i]? = some a → fixed[j]? = some b →
      Apart a.1 a.2 b.1 b.2)
    (hex : ∀ e ∈ ex, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hfx : ∀ e ∈ ex, ∀ r ∈ fixed, Apart e.1 e.2 r.1 r.2)
    (hpair : ∀ j j' e e', j ≠ j' → (fixed.length + j ∉ ro ∨ fixed.length + j' ∉ ro) →
      ex[j]? = some e → ex[j']? = some e' → Apart e.1 e.2 e'.1 e'.2) :
    (env m fixed ex ro ret).WFRo := by
  refine Env.wf_of_ro (allOf_forall fun e he ↦ ?_) fun r r' b b' n n' hro hne hb hb' ↦ ?_
  · change e ∈ fixed ++ ex at he
    rcases List.mem_append.mp he with he | he
    · exact hfix e he
    · exact hex e he
  · change (fixed ++ ex)[r]? = some (b, n) at hb
    change (fixed ++ ex)[r']? = some (b', n') at hb'
    by_cases hr : r < fixed.length <;> by_cases hr' : r' < fixed.length
    · rw [List.getElem?_append_left hr] at hb
      rw [List.getElem?_append_left hr'] at hb'
      exact hfap _ _ _ _ hne hb hb'
    · rw [List.getElem?_append_left hr] at hb
      rw [List.getElem?_append_right (by omega)] at hb'
      exact (hfx _ (List.mem_of_getElem? hb') _ (List.mem_of_getElem? hb)).symm
    · rw [List.getElem?_append_right (by omega)] at hb
      rw [List.getElem?_append_left hr'] at hb'
      exact hfx _ (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hb')
    · rw [List.getElem?_append_right (by omega)] at hb hb'
      exact hpair (r - fixed.length) (r' - fixed.length) _ _ (by omega)
        (.inl (by rw [show fixed.length + (r - fixed.length) = r by omega]; exact hro)) hb hb'

/-- **The machine at a piece's start matches `state`**: RSP 8 above the frame's base (region 0),
the loop's words `ws0` and the piece's `ws` in memory, the registers, labels, bounds and aliases
as given. -/
theorem env_match {sizes : List Nat} (hsz : sizes = fixed.map (·.2)) {b0 : BitVec 64} {n0 : Nat}
    (h0 : fixed[0]? = some (b0, n0)) (hrsp : rspOf m = b0 + 8#64) {ws0 : List Write}
    {regs : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)}
    {labs : List (Label × Nat)} {bd : List (Sym × Nat)}
    (hws0 : ∀ w ∈ ws0, ∀ i < w.n,
      m.dmem.get? ((env m fixed ex ro ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (env m fixed ex ro ret)) i))
    (hlabs : ∀ l ∈ labs, (env m fixed ex ro ret).base l.2 = (Kraken.label! l.1).toBitVec)
    (hbd : ∀ q ∈ bd, (q.1.eval (env m fixed ex ro ret)).toNat < q.2)
    (hregs : ∀ p ∈ regs, m.regs.get64 p.1 = p.2.eval (env m fixed ex ro ret))
    (hws : ∀ w ∈ ws, ∀ i < w.n,
      m.dmem.get? ((env m fixed ex ro ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (env m fixed ex ro ret)) i))
    (hal : ∀ p ∈ al, p.1.eval (env m fixed ex ro ret) =
      (env m fixed ex ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) :
    Match (env m fixed ex ro ret) (state sizes ws0 (ex.map (·.2)) ro regs ws al labs bd) m := by
  subst hsz
  have hregs' : AllOf (fun p : Reg64 × Sym ↦ m.regs.get64 p.1 = p.2.eval (env m fixed ex ro ret))
      ((.rsp, .ptr 0 8) :: regs) := by
    refine ⟨?_, allOf_forall hregs⟩
    show rspOf m = Sym.eval _ (Sym.ptr 0 ((8 : Nat) : Int))
    rw [env_ptr h0 8, hrsp]
  refine { match_ofMachine_ro (ro := ro) (sregions := fixed.map (·.2) ++ ex.map (·.2))
      (labels := labs) (bounds := bd) ?_ hregs' (allOf_forall hlabs) (allOf_forall hbd)
      (allOf_forall hal) with known := ?_ }
  · show RegionsOk (fixed.map (·.2) ++ ex.map (·.2)) (fixed ++ ex)
    rw [← List.map_append]
    exact regionsOk_snd _
  · intro w hw i hi
    rcases List.mem_append.mp hw with hw | hw
    · exact hws0 w hw i hi
    · exact hws w hw i hi

omit [Kraken.Labels] in
/-- A word's bytes, as a known `Write` of a region based at `b` reads them: the word at
`b + o` of `n` bytes, the value `x`'s bytes. -/
theorem known_of_wordAt {d : DataMem} {b x : BitVec 64} {o n v : Nat}
    (h : WordAt d (b + BitVec.ofNat 64 o) n v) (hx : x.toNat = v) {i : Nat}
    (hi : i < n) : d.get? (b + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, Hints.get?_of_wordAt h hi, Hints.byteOf_eq', hx]

/-- **A load from a region whose bytes hold a word.** -/
theorem load_of_wordAt {env : Env} {r o n v : Nat} {b : BitVec 64}
    (hb : env.base r = b) (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) :
    env.load r o n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, h.2]

omit [Kraken.Labels] in
/-- A word of `n` bytes is below `256 ^ n`. -/
theorem lt_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) :
    v < 256 ^ n := by
  rw [← h.2]
  unfold wordOf
  clear h
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.pow_zero, Nat.lt_one_iff]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.pow_succ]
    have := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
    have h := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ this)
    omega

end

/-! ## Agreement -/

section
variable {d d' : DataMem}

/-- **A load's word**: a load of `n ≤ 8` bytes from a region at `b`, its bytes data memory. -/
theorem wordAt_load [Kraken.Labels] {env : Env} {r o n : Nat} {b : BitVec 64} (hb : env.base r = b)
    (hmap : Mapped env.mem0 (b + BitVec.ofNat 64 o) n) (hn : n ≤ 8) :
    WordAt env.mem0 (b + BitVec.ofNat 64 o) n (env.load r o n).toNat := by
  have hlt : wordOf env.mem0 (b + BitVec.ofNat 64 o) n < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (lt_of_wordAt (d := env.mem0) ⟨hmap, rfl⟩)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) (by decide))
  refine ⟨hmap, ?_⟩
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- A word at the start of a range where memory agrees. -/
theorem wordAt_of_agree0 {a : BitVec 64} {N n v : Nat} (h : WordAt d a n v) (hn : n ≤ N)
    (hag : ∀ p, InRange a N p → d'.get? p = d.get? p) : WordAt d' a n v :=
  h.of_agree fun i hi ↦ hag _ (inRange_off0 (by omega))

theorem inRange_mono {a p : BitVec 64} {n N : Nat} (h : n ≤ N) (hp : InRange a n p) :
    InRange a N p := Nat.lt_of_lt_of_le hp h

theorem inRegions_mono {l l' : List Region} (h : ∀ r ∈ l, r ∈ l') {p : BitVec 64}
    (hp : InRegions l p) : InRegions l' p :=
  let ⟨r, hr, hp⟩ := hp; ⟨r, h r hr, hp⟩

/-- Two words at one place are one. -/
theorem wordAt_unique {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v) (h' : WordAt d a n v') :
    v = v' := h.2.symm.trans h'.2

/-- A `Vec`'s block holds its element `i < cap`'s bytes. -/
theorem VecHdr.inBlock {h : VecHdr} {size i j : Nat} (hi : i < h.cap.toNat) (hj : j < size) :
    InRegions (h.block size) (h.ptr + BitVec.ofNat 64 (size * i) + BitVec.ofNat 64 j) := by
  have hc : h.cap ≠ 0 := fun h0 ↦ by simp [h0] at hi
  refine ⟨(h.ptr, size * h.cap.toNat), by simp only [VecHdr.block, hc, ite_false,
    List.mem_singleton], inRange_off ?_⟩
  have : size * (i + 1) ≤ size * h.cap.toNat := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  omega

/-- A byte of element `i < cap` of a `Vec`'s elements is in its block. -/
theorem VecHdr.inBlock_of {h : VecHdr} {size i : Nat} (hi : i < h.cap.toNat) {p : BitVec 64}
    (hp : InRange (h.ptr + BitVec.ofNat 64 (size * i)) size p) : InRegions (h.block size) p := by
  have hc : h.cap ≠ 0 := fun h0 ↦ by simp [h0] at hi
  refine ⟨(h.ptr, size * h.cap.toNat), by simp only [VecHdr.block, hc, ite_false,
    List.mem_singleton], inRange_sub ?_ hp⟩
  have : size * (i + 1) ≤ size * h.cap.toNat := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  exact this

/-- **A stream stays** where memory agrees on its 40 bytes. -/
theorem streamAt_of_agree {a : BitVec 64} {e : BitVec 64 × Nat}
    {st : ProverAsm.Model.Execute.Stream} (h : SegRun.StreamAt d a e st)
    (hag : ∀ p, InRange a 40 p → d'.get? p = d.get? p) : SegRun.StreamAt d' a e st :=
  ⟨WordAt.of_agreeIn (o := 16) h.entries (by decide) hag,
    WordAt.of_agreeIn (o := 24) h.len (by decide) hag, h.present, h.size,
    WordAt.of_agreeIn (o := 32) h.next (by decide) hag⟩

end

/-- **Two ranges that share no byte are apart**, neither wrapping. -/
theorem apart_of_forall {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ j < n, ¬ InRange b k (a + BitVec.ofNat 64 j)) :
    Apart a n b k := by
  unfold Apart
  unfold NoWrap at ha hb
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hab : a.toNat ≤ b.toNat
  · have hj := h (b.toNat - a.toNat) (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  · have hj := h 0 (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega

/-! ## Arithmetic the loops' walks meet -/

/-- `x + 1` in 32 bits, of a `u32` `x` below `2 ^ 32 - 1`. -/
theorem add32_one {x : Nat} (hx : x + 1 < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega),
    show 1 % 2 ^ 64 % 2 ^ 32 = 1 from rfl, Nat.mod_eq_of_lt hx]

/-- `(i + 4 i) · 8 = 40 i`, as the code forms a hint's offset. -/
theorem i5_mul8 (i : Nat) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 i * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (40 * i) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  ring

/-- `i · 4` as `BitVec.ofNat`. -/
theorem mul4 (i : Nat) : BitVec.ofNat 64 i * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * i) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- `x <u y` of two 64-bit values. -/
theorem ult_eval {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

/-- `x = y` of two 64-bit values. -/
theorem eq_eval {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : x = y
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    exact h this

/-- `x ≤ y` (`jbe` after `cmp y, x`: `x <u y` or equal), both 64-bit. -/
theorem cmpLe_eval {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (x ≤ y) := by
  rw [ult_eval hx hy, eq_eval hx hy]
  by_cases h : x < y
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : x = y
    · simp [h']
    · simp only [h, h', decide_false, Bool.or_false]; symm; simp only [decide_eq_false_iff_not]; omega

/-- `max(y, x)` as `cmova` selects it: `x` unless `x ≤ y`, both 64-bit. -/
theorem selMax_eval {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) &&
        !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y))) = true
      then BitVec.ofNat 64 x else BitVec.ofNat 64 y) = BitVec.ofNat 64 (max y x) := by
  rw [ult_eval hx hy, eq_eval hx hy]
  by_cases h : y < x
  · have hc : (!decide (x < y) && !decide (x = y)) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    simp only [hc, ↓reduceIte, Nat.max_eq_right h.le]
  · have hc : (!decide (x < y) && !decide (x = y)) = false := by
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.max_eq_left (Nat.not_lt.mp h)]

/-- A logical right shift by `j < 64`. -/
theorem shr_toNat (x : BitVec 64) {j : Nat} (hj : j < 64) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 j)).toNat = x.toNat / 2 ^ j := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 j) = j := by
    simp only [shiftCount, low, Width.bits, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 8 by omega)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, hs]
  rw [show x.ushiftRight j = x >>> j from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- A zero-extended byte. -/
theorem zext8_toNat {x : BitVec 64} (hx : x.toNat < 256) :
    (UnOp.apply (.zext .W8) .W32 x).toNat = x.toNat := by
  simp [UnOp.apply, ext, low, Width.bits]
  omega

/-- `(pc + 2 pc) · 16 = 48 pc`, as the code forms an op's offset. -/
theorem opOff_eval {pc : Nat} (hpc : pc < 2 ^ 32) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 pc)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 pc) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (48 * pc) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, hs, BitVec.toNat_shiftLeft,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show pc < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (2 : Nat) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show pc * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show pc + pc * 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (pc + pc * 2) * 2 ^ 4 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 48 * pc < 2 ^ 64 by omega)]
  omega

/-- A flag byte (`0` or `1`) or-ed with a `setcc` byte (`0` or `1`) merged into a register: the
condition or the flag (`orb %al, (m)` after `setcc %al`). -/
theorem orFlag_eval (y : BitVec 64) (a c : Bool) :
    BinOp.apply .or .W8 (BitVec.ofNat 64 (if a then 1 else 0))
      (BinOp.apply .merge .W8 y (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) =
      BitVec.ofNat 64 (if c || a then 1 else 0) := by
  have hm : ∀ z : BitVec 64, low .W8 (BinOp.apply .merge .W8 y z) = low .W8 z :=
    fun z ↦ NativeRustcX64.Sym.setWidth_replaceLow y (low .W8 z)
  simp only [BinOp.apply] at hm ⊢
  rw [hm]
  cases a <;> cases c <;> decide

/-- A value's low 32 bits. -/
theorem low32_toNat (x : BitVec 64) : (low .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp [low, BitVec.toNat_setWidth]

/-- A value's low byte. -/
theorem low8_toNat (x : BitVec 64) : (low .W8 x).toNat = x.toNat % 2 ^ 8 := by
  simp [low, BitVec.toNat_setWidth]

/-- `x = y` in 32 bits. -/
theorem eq32_apply (x y : BitVec 64) :
    CmpOp.apply .eq .W32 x y = decide (x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, ← low32_toNat]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

/-- `x < y` in 32 bits. -/
theorem ult32_apply (x y : BitVec 64) :
    CmpOp.apply .ult .W32 x y = decide (x.toNat % 2 ^ 32 < y.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, BitVec.ult, low32_toNat]

/-- `x = y` in a byte. -/
theorem eq8_apply (x y : BitVec 64) :
    CmpOp.apply .eq .W8 x y = decide (x.toNat % 2 ^ 8 = y.toNat % 2 ^ 8) := by
  simp only [CmpOp.apply, ← low8_toNat]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

/-- `x = y` in 64 bits. -/
theorem eq64_apply (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

/-- `x < y` in 64 bits. -/
theorem ult64_apply (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, BitVec.ult, low_W64]

/-- `x & x` in 32 bits: `x`'s low half. -/
theorem and32_self_toNat (x : BitVec 64) : (BinOp.apply .and .W32 x x).toNat = x.toNat % 2 ^ 32 := by
  simp only [BinOp.apply, BitVec.and_self, ext, BitVec.toNat_setWidth, low32_toNat]
  omega

/-- `x & x` in 64 bits. -/
theorem and64_self (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp only [BinOp.apply, BitVec.and_self, low_W64, ext_W64]

/-- `x & x` in a byte: `x`'s low byte. -/
theorem and8_self_toNat (x : BitVec 64) : (BinOp.apply .and .W8 x x).toNat = x.toNat % 2 ^ 8 := by
  simp only [BinOp.apply, BitVec.and_self, ext, BitVec.toNat_setWidth, low8_toNat]
  omega

/-- A 32-bit truncation. -/
theorem trunc32_eval (x : BitVec 64) : UnOp.apply .trunc .W32 x = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, BitVec.toNat_setWidth, low32_toNat, BitVec.toNat_ofNat]

/-- `j - 1` in 64 bits, `j ≥ 1`. -/
theorem pred_eval {j : Nat} (h1 : 1 ≤ j) (hj : j < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  omega

/-- `j + (2^64 - 1)` in 64 bits: `j - 1`, `j ≥ 1`. -/
theorem addM1_eval {j : Nat} (h1 : 1 ≤ j) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 18446744073709551615) =
      BitVec.ofNat 64 (j - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  omega

/-- `j << 5` in 64 bits. -/
theorem shl5_eval (j : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * j) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  omega


/-- `x >u y` in 32 bits (`ja`). -/
theorem gt32_apply (x y : BitVec 64) :
    (!CmpOp.apply .ult .W32 x y && !CmpOp.apply .eq .W32 x y) =
      decide (y.toNat % 2 ^ 32 < x.toNat % 2 ^ 32) := by
  rw [ult32_apply, eq32_apply]
  generalize x.toNat % 2 ^ 32 = p
  generalize y.toNat % 2 ^ 32 = q
  by_cases h1 : p < q <;> by_cases h2 : p = q <;> simp [h1, h2] <;> omega

/-- `x >u y` in 64 bits (`ja`). -/
theorem gt64_apply (x y : BitVec 64) :
    (!CmpOp.apply .ult .W64 x y && !CmpOp.apply .eq .W64 x y) = decide (y.toNat < x.toNat) := by
  rw [ult64_apply, eq64_apply]
  by_cases h1 : x.toNat < y.toNat <;> by_cases h2 : x.toNat = y.toNat <;> simp [h1, h2] <;> omega

/-- `x ≤u y` in 64 bits (`jbe`). -/
theorem le64_apply (x y : BitVec 64) :
    (CmpOp.apply .ult .W64 x y || CmpOp.apply .eq .W64 x y) = decide (x.toNat ≤ y.toNat) := by
  rw [ult64_apply, eq64_apply]
  by_cases h1 : x.toNat < y.toNat <;> by_cases h2 : x.toNat = y.toNat <;> simp [h1, h2] <;> omega

/-- A byte merged into a register (`movb`, `setcc`): the register's low byte the byte's. -/
theorem merge8_toNat (x y : BitVec 64) :
    (BinOp.apply .merge .W8 x y).toNat % 2 ^ 8 = y.toNat % 2 ^ 8 := by
  rw [← low8_toNat, ← low8_toNat]
  exact congrArg BitVec.toNat (NativeRustcX64.Sym.setWidth_replaceLow x (low .W8 y))


/-- `x - y` in 64 bits, `y ≤ x`. -/
theorem sub_eval {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x - y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  omega

/-- A 64-bit literal's value. -/
theorem toNat_ofNat64 {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end

end ProverX64V3Clmul.Execute.LoopEnv
