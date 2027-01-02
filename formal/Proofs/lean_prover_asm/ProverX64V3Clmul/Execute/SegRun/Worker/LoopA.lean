module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RunCutW
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The segment worker (x86-64): `start(a)`'s cursors

- `laneW_eval`, `oneW_eval`, `cur_of_win`: the value a loop writes at entry `i` is `start(a)`'s
  cursor `i` (`curAt`);
- `aliases_loop`: a loop cut's aliases;
- `alloc1_step`: after `malloc` of the block, a stop on a null pointer, else the vector loop (eight
  cursors or more) or the scalar loop from entry `0`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## Values -/

section
variable [Host]

theorem laneW_eval (E : Env) (o : Nat) :
    (laneW o).eval E = E.load 16 o 8 + E.load 15 o 8 * (E.vars 30 + 18446744073709551614#64) := by
  have h32 : (BitVec.toNat (low Width.W8 32#64) &&& shiftMask Width.W64) = 32 := by decide
  simp only [laneW, mask32, kS, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount, h32]
  have hs : ∀ x : BitVec 64, x.ushiftRight 32 = x >>> 32 := fun _ ↦ rfl
  simp only [hs]
  rw [lane_mul, BitVec.add_comm]

theorem oneW_eval (E : Env) :
    oneW.eval E = E.load 16 0 8 + E.load 15 0 8 * (E.vars 30 + 18446744073709551614#64) := by
  simp only [oneW, kS, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem gOf_none {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) (env : Env) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

theorem gOf_some {σ : List (Nat × Sym)} {j : Nat} {e : Sym} (h : σ.lookup j = some e) (env : Env) :
    gOf σ env j = e.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

theorem eval_addv (E : Env) (p : Nat) (s : Sym) :
    (Sym.bin .add .W64 (.var p) s).eval E = E.vars p + s.eval E := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem eval_inc (E : Env) (j : Nat) : (inc j).eval E = E.vars j + 1#64 := by
  simp only [inc, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem eval_addm8 (E : Env) (s i : Sym) :
    (Sym.bin .add .W64 s (.bin .mul .W64 i (.lit 8))).eval E = s.eval E + i.eval E * 8#64 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- The count tested against `8` (`cmp $8, %r`). -/
theorem cond_ge8 {E : Env} {j n : Nat} (hj : E.vars j = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    {b : Bool} (h : (SBool.cmp .ult .W64 (.var j) (.lit 8)).not.eval E = b) :
    8 ≤ n ↔ b = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hj, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn] at h
  subst h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  rfl

end

section
variable [GPowTable T] [SharedGPowTable T] [Host] {c : Call T}

/-- **The value a loop writes** at entry `i0 + j`: the windows of the steps and the cursors at
entry `i0`, `k = a`, read as at the entry; `start(a)`'s cursor. -/
theorem cur_of_win (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl xb F d)
    (hcc : cc < c.hi) {E : Env} (hm0 : E.mem0 = d.dmem) {i0 : Nat}
    (h15 : E.base 15 = c.hd.ptr + BitVec.ofNat 64 (8 * i0))
    (h16 : E.base 16 = c.hc.ptr + BitVec.ofNat 64 (8 * i0))
    (h30 : E.vars 30 = BitVec.ofNat 64 (c.ka cc)) {j : Nat} (hj : i0 + j < c.nn) :
    E.load 16 (8 * j) 8 + E.load 15 (8 * j) 8 * (E.vars 30 + 18446744073709551614#64) =
      curAt c (c.ka cc) (i0 + j) := by
  have hcl : i0 + j < c.p.at2.cursors.length := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
  have hdl : i0 + j < c.p.dcur.length := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
  have hlen : c.hi < c.bs.length := he.hi
  have a2 : 2 ≤ c.ka cc := he.two cc (by omega)
  have ea : ∀ (p : BitVec 64), p + BitVec.ofNat 64 (8 * i0) + BitVec.ofNat 64 (8 * j) =
      p + BitVec.ofNat 64 (8 * (i0 + j)) := fun p ↦ by rw [addr_add, Nat.mul_add]
  have w16 := h.word he hcc Call.hc_mem (o := 8 * (i0 + j))
    (show 8 * (i0 + j) + 8 ≤ 8 * c.p.at2.cursors.length by omega) (he.pred.cursor _ hcl)
  have w15 := h.word he hcc Call.hd_mem (o := 8 * (i0 + j))
    (show 8 * (i0 + j) + 8 ≤ 8 * c.p.dcur.length by omega) (he.pred.dcur _ hdl)
  rw [← ea, ← h16, ← hm0] at w16
  rw [← ea, ← h15, ← hm0] at w15
  rw [load_of rfl w16, load_of rfl w15, h30, sub2_val a2, cur_val]
  simp only [curAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl,
    List.getElem?_eq_getElem hdl, Option.getD_some]

omit [GPowTable T] [SharedGPowTable T] in
/-- **A loop cut's aliases**: the bounds' windows, and the loop's windows (`more`). -/
theorem aliases_loop {B : Cut2} {more : List (Sym × Nat × Int)}
    (hal : B.aliases = [bwinA, bwinA1] ++ more) {g : Nat → BitVec 64} {cc : Nat}
    (hg : Ghosts c g cc) {env : Env} (h10 : env.regions[10]? = some (g 25, 16))
    (hv : ∀ j, env.vars j = g j)
    (hmore : ∀ q ∈ more, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2) :
    ∀ q ∈ B.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal, List.mem_append] at hq
  rcases hq with hq | hq
  · exact aliases_head hg h10 hv q hq
  · exact hmore q hq

end

/-! ## The cursors' count -/

/-- A mask of the bits `m` to `k - 1` keeps the multiple of `2 ^ m` below. -/
theorem and_mask (x k m : Nat) (hm : m ≤ k) (hx : x < 2 ^ k) :
    x &&& (2 ^ k - 2 ^ m) = 2 ^ m * (x / 2 ^ m) := by
  have hs : 2 ^ k - 2 ^ m = 2 ^ m * (2 ^ (k - m) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' hm]
  rw [hs]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases hi : m ≤ i
  · rw [Nat.sub_add_cancel hi]
    by_cases hk : i < k
    · simp [hi, show i - m < k - m by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

section
variable [Host] {E : Env} {n : Nat}

theorem eval_n8 (h : E.vars 39 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    (n8S.eval E).toNat = 8 * n := by
  show (BinOp.apply .mul .W64 (E.vars 39) (BitVec.ofNat 64 8)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, h, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show 8 % 2 ^ 64 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- `64 ⌊n / 8⌋`, the first vector loop's end byte offset. -/
theorem eval_endS (h : E.vars 39 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    endS.eval E = BitVec.ofNat 64 (64 * (n / 8)) := by
  show BinOp.apply .and .W64 (n8S.eval E) (BitVec.ofNat 64 9223372036854775744) = _
  have h8 := eval_n8 h hn
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, h8, BitVec.toNat_ofNat]
  rw [show 9223372036854775744 % 2 ^ 64 = 2 ^ 63 - 2 ^ 6 from rfl,
    and_mask _ _ _ (by decide) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `8 ⌊n / 8⌋`, the vector loops' end index. -/
theorem eval_nFloor (h : E.vars 39 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    nFloorS.eval E = BitVec.ofNat 64 (8 * (n / 8)) := by
  show BinOp.apply .and .W64 (E.vars 39) (BitVec.ofNat 64 1152921504606846968) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, h, BitVec.toNat_ofNat]
  rw [show 1152921504606846968 % 2 ^ 64 = 2 ^ 60 - 2 ^ 3 from rfl,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), and_mask _ _ _ (by decide) hn,
    show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- An inequality test (`cmp`, `jne`). -/
theorem cond_neq {a b : Sym} {bb : Bool} (h : (SBool.cmp .eq .W64 a b).not.eval E = bb) :
    a.eval E = b.eval E ↔ bb = false := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

end

/-! ## Writes of a loop's leaf -/

/-- **A word a leaf writes**: 8 bytes at `o` of region `r`, as `findWrite` finds them. -/
theorem word_of_write [Host] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r o : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hb hle hw)

/-- `m` entries and `n` more are `m + n`. -/
theorem Filled.ext {c : Call T} {d : DataMem} {b : BitVec 64} {k m n : Nat} (h : Filled c d b k m)
    (hn : ∀ j < n, WordAt d (b + BitVec.ofNat 64 (8 * (m + j))) 8 (curAt c k (m + j)).toNat) :
    Filled c d b k (m + n) := fun i hi ↦ by
  by_cases him : i < m
  · exact h i him
  · have := hn (i - m) (by omega)
    rwa [show m + (i - m) = i by omega] at this

section
variable [GPowTable T] [SharedGPowTable T] [Host] {c : Call T}

/-- **A block's first entries stay** under a loop leaf's writes: the frame and the block's window
past them. -/
theorem filled_leaf (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    {blk : BitVec 64} (hq : (blk, c.blk) ∈ xb) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {o sz : Nat}
    (h17 : env.regions[17]? = some (blk + BitVec.ofNat 64 o, sz)) (hle : o + sz ≤ c.blk)
    (hs : SameOutside d.dmem d'.dmem (InLim env [(0, 0, frameSize), (17, 0, sz)])) {k m : Nat}
    (hm : 8 * m ≤ o) (hf : Filled c d.dmem blk k m) : Filled c d'.dmem blk k m := by
  have hq' : (blk, c.blk) ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hq
  have hnw := (h.rt.handed _ hq').2.1
  unfold NoWrap at hnw
  simp only at hnw
  refine hf.keep fun i hi ↦ hs _ fun hin ↦ ?_
  have hib : i < c.blk := by omega
  rcases inLim_win hin with hin | ⟨b, n, hb, j, hj, hje⟩
  · obtain ⟨-, hr⟩ := frame_write he h0 hin
    obtain ⟨t, ht, hte⟩ := inRange_addr hr
    exact Fr.heapish_not_clean (h.rt.heapish hq' i hib) he.ok.frame_clean ht hte
  · rw [h17] at hb
    cases hb
    have := congrArg BitVec.toNat hje
    rw [toNat_add_ofNat _ _ (by omega), addr_add, toNat_add_ofNat _ _ (by omega)] at this
    omega

end

/-! ## After the first `malloc` -/

theorem vec1_rs : vec1.rs = entryRs ++ envRs ++ winRs 44 64 := rfl
theorem one1_rs : one1.rs = entryRs ++ envRs ++ winRs 50 8 := rfl
theorem vec2_rs : vec2.rs = entryRs ++ envRs ++ winRs 54 64 := rfl
theorem one2_rs : one2.rs = entryRs ++ envRs ++ winRs 58 8 := rfl

variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **After `malloc` of `start(a)`'s block**: a stop on a null pointer; else `start(a)`'s vector
loop from its start with eight cursors or more, its scalar loop with fewer. -/
theorem alloc1_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize c.Out (heap c 2) alloc1 (Pa1 c) g st) :
    Goal k ρ c 2 g st := by
  obtain ⟨cc, xb, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hlg, hpos, hblk⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hokV, hcvV, hokO, hcvO⟩ := ok_alloc1
  have r0 := (ok_loop1).1
  set E := alloc1.envAt k g st.data with hE
  have h0 := region0 (B := alloc1) rfl hA
  have hn60 := hpg.nlt
  have hn64 : c.nn < 2 ^ 64 := by omega
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  refine At2.walkE hρ.ok hp hA (hρ.cut15 he hA rfl rfl (by decide) hg hhi) wAlloc1 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc0, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact (stop_leaf he hρ hp (B := alloc1) rfl hA hm r0 ok_abort.1 (by decide) hpc
      ((hblk.resolve_right fun h ↦ h.1 (nz_null (E := E) (x := .var 40) (v := g 40) rfl hc0.1)).2.2)).monoR fun _ h ↦ .inl (.inr h)
  all_goals
    have h40 : g 40 ≠ 0 := fun h0' ↦ absurd ((nz_eval (E := E) (x := .var 40) (n := 0)
      (by show g 40 = _; rw [h0']; rfl) (by decide)).symm.trans hc.2.1) (by decide)
    have hxb : xb = [(g 40, c.blk)] := by
      rcases hblk with ⟨h, -, -⟩ | ⟨-, h⟩
      · exact absurd h h40
      · exact h
    subst hxb
  · -- the vector loop from byte offset 0
    have hm : Match E wAlloc1.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + vec1.i) := hpc
    set σ := ((41, .var 40) :: byteσB 40 (.lit 0) : List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, σ.lookup j = none → g' j = g j := fun j h ↦ gOf_none h E
    have g41 : g' 41 = g 40 := rfl
    have g43 : g' 43 = 0#64 := rfl
    have g44 : g' 44 = c.hd.ptr + BitVec.ofNat 64 0 := by
      show E.vars 47 + 0#64 = _; rw [show E.vars 47 = g 47 from rfl, hlg.steps]
    have g45 : g' 45 = c.hc.ptr + BitVec.ofNat 64 0 := by
      show E.vars 48 + 0#64 = _; rw [show E.vars 48 = g 48 from rfl, hlg.curs]
    have g46 : g' 46 = g' 41 + BitVec.ofNat 64 0 := rfl
    have h8 : 8 ≤ c.nn := (cond_ge8 (E := E) (j := 39) hpg.n hn64 hc.1).mpr rfl
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hpg' : PredG c g' := ⟨(k' 39 rfl).trans hpg.n, hpg.nlt, (k' 108 rfl).trans hpg.nf,
      (k' 109 rfl).trans hpg.dnf, (k' 110 rfl).trans hpg.fp, (k' 111 rfl).trans hpg.stride⟩
    have hlg' : LoopG c g' := ⟨(k' 47 rfl).trans hlg.steps, (k' 48 rfl).trans hlg.curs⟩
    have hw : WinOk c g' 44 64 (g' 41) 0 :=
      ⟨⟨g44, g45, g46⟩, by simp only [Call.blk]; omega, by decide⟩
    have hmid' := hmid.leaf he hlo hhi (hk hm) h0 (hm.sameOutside_within hA.wf (edgeOk2_within hokV))
    have hP : Pv1 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41]; exact hmid'⟩, hpg', hlg', h8,
        by rw [g41]; exact h40, by rw [g43]; rfl, by rw [g43]; simp; omega,
        by rw [g43]; exact hw.win, by rw [g43]; intro i hi; simp at hi⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 3) vec1 (Pv1 c) g' st' :=
      hA.next hm hpc hokV
        (fresh_win he vec1_rs rfl rfl hbg2 hg2 hhi hw hmid'.rt (List.mem_singleton_self _)
          hmid'.kept)
        (aliases_loop (B := vec1) rfl hg2 rfl (fun _ ↦ rfl) fun q hq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          have z : BitVec.ofInt 64 0 = 0#64 := rfl
          rcases hq with rfl | rfl | rfl
          · rw [Env.base_eq (win_get vec1_rs g' (i := 0) (by decide)), eval_addv]
            show g' 47 + g' 43 = g' 44 + _
            rw [g43, g44, k' 47 rfl, hlg.steps, z]; simp only [BitVec.add_zero]
          · rw [Env.base_eq (win_get vec1_rs g' (i := 1) (by decide)), eval_addv]
            show g' 48 + g' 43 = g' 45 + _
            rw [g43, g45, k' 48 rfl, hlg.curs, z]; simp only [BitVec.add_zero]
          · rw [Env.base_eq (win_get vec1_rs g' (i := 2) (by decide)), eval_addv]
            show g' 41 + g' 43 = g' 46 + _
            rw [g43, g46, z]; simp only [BitVec.add_zero])
        (fun q hq ↦ by
          simp only [vec1, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (covered_cov (fun _ _ ↦ rfl) hcvV fun _ h ↦ h) hP
    exact .done _ (.inr ⟨3, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)
  · -- the scalar loop from entry 0
    have hm : Match E wAlloc1.S2 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + one1.i) := hpc
    set σ := ((41, .var 40) :: (49, .lit 0) :: winσ (.var 47) (.var 48) (.var 40) 50 (.lit 0) :
      List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, σ.lookup j = none → g' j = g j := fun j h ↦ gOf_none h E
    have g41 : g' 41 = g 40 := rfl
    have g49 : g' 49 = 0#64 := rfl
    have z8 : ∀ x : BitVec 64, x + 0#64 * 8#64 = x + BitVec.ofNat 64 (8 * 0) := fun _ ↦ rfl
    have g50 : g' 50 = c.hd.ptr + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 47 + 0#64 * 8#64 = _; rw [show E.vars 47 = g 47 from rfl, hlg.steps]; rfl
    have g51 : g' 51 = c.hc.ptr + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 48 + 0#64 * 8#64 = _; rw [show E.vars 48 = g 48 from rfl, hlg.curs]; rfl
    have g52 : g' 52 = g' 41 + BitVec.ofNat 64 (8 * 0) := z8 _
    have h8 : c.nn < 8 := Nat.lt_of_not_le fun h ↦
      absurd ((cond_ge8 (E := E) (j := 39) hpg.n hn64 hc.1).mp h) (by decide)
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hpg' : PredG c g' := ⟨(k' 39 rfl).trans hpg.n, hpg.nlt, (k' 108 rfl).trans hpg.nf,
      (k' 109 rfl).trans hpg.dnf, (k' 110 rfl).trans hpg.fp, (k' 111 rfl).trans hpg.stride⟩
    have hlg' : LoopG c g' := ⟨(k' 47 rfl).trans hlg.steps, (k' 48 rfl).trans hlg.curs⟩
    have hw : WinOk c g' 50 8 (g' 41) (8 * 0) :=
      ⟨⟨g50, g51, g52⟩, by simp only [Call.blk]; omega, by decide⟩
    have hmid' := hmid.leaf he hlo hhi (hk hm) h0 (hm.sameOutside_within hA.wf (edgeOk2_within hokO))
    have hP : Po1 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41]; exact hmid'⟩, hpg', hlg',
        by rw [g41]; exact h40, by rw [g49]; simpa using hpos,
        by rw [g49]; exact hw.win, by rw [g49]; intro i hi; simp at hi⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 4) one1 (Po1 c) g' st' :=
      hA.next hm hpc hokO
        (fresh_win he one1_rs rfl rfl hbg2 hg2 hhi hw hmid'.rt (List.mem_singleton_self _)
          hmid'.kept)
        (aliases_loop (B := one1) rfl hg2 rfl (fun _ ↦ rfl) fun q hq ↦ by
          simp only [winAl, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · rw [Env.base_eq (win_get one1_rs g' (i := 0) (by decide)), at8, eval_addm8]
            show g' 47 + g' 49 * 8#64 = g' 50 + _
            rw [g49, g50, k' 47 rfl, hlg.steps]; simp only [BitVec.zero_mul, BitVec.add_zero, Nat.mul_zero,
              show BitVec.ofInt 64 0 = 0#64 from rfl]
          · rw [Env.base_eq (win_get one1_rs g' (i := 1) (by decide)), at8, eval_addm8]
            show g' 48 + g' 49 * 8#64 = g' 51 + _
            rw [g49, g51, k' 48 rfl, hlg.curs]; simp only [BitVec.zero_mul, BitVec.add_zero, Nat.mul_zero,
              show BitVec.ofInt 64 0 = 0#64 from rfl]
          · rw [Env.base_eq (win_get one1_rs g' (i := 2) (by decide)), at8, eval_addm8]
            show g' 41 + g' 49 * 8#64 = g' 52 + _
            rw [g49, g52]; simp only [BitVec.zero_mul, BitVec.add_zero, Nat.mul_zero,
              show BitVec.ofInt 64 0 = 0#64 from rfl])
        (fun q hq ↦ by
          simp only [one1, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (covered_cov (fun _ _ ↦ rfl) hcvO fun _ h ↦ h) hP
    exact .done _ (.inr ⟨4, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)


/-! ## `start(a)`'s vector loop -/

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- A loop leaf's writes are covered: the frame's by the next cut's dirty range, the block
window's by the heap. -/
theorem cov_loop {A : Cut2} (hA : A.dirty = lim0) {E E' : Env} {D : List (Nat × Nat × Nat)}
    (hfr : ∀ a, InLim E lim0 a → InLim E' D a) {sz : Nat}
    (hwin : ∀ a, InLim E [(17, 0, sz)] a → c.fr.Heapish a) {g g' : Nat → BitVec 64} {j j' : Nat} :
    ∀ a, InLim E (A.dirty ++ limW sz) a ∨ heap c j g a → InLim E' D a ∨ heap c j' g' a := by
  intro a h
  rcases h with h | h
  · rw [hA, inLim_append] at h
    rcases h with h | ⟨q, hq, hr⟩
    · exact .inl (hfr a h)
    · simp only [limW, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl (hfr a ⟨_, List.mem_singleton_self _, hr⟩)
      · exact .inr (.inl (hwin a ⟨_, List.mem_singleton_self _, hr⟩))
  · exact .inr h

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- A byte of a block's window is heapish. -/
theorem win_heapish [Host] {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {d : MachineData} (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d)
    {blk : BitVec 64} (hq : (blk, c.blk) ∈ xb) {o sz : Nat} (hle : o + sz ≤ c.blk) (hpos : 0 < sz)
    {E : Env} (h17 : E.regions[17]? = some (blk + BitVec.ofNat 64 o, sz)) :
    ∀ a, InLim E [(17, 0, sz)] a → c.fr.Heapish a := by
  intro a ⟨q, hq', b, n, hb, h1, h2⟩
  rw [List.mem_singleton] at hq'
  subst hq'
  rw [h17] at hb
  cases hb
  simp only [Nat.add_zero] at h1 h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := blk + BitVec.ofNat 64 o) (n := sz) h1 h2
  exact ((blk_win hrt hq hle hpos).2.2 i hi).1

/-- **`malloc` of `start(b)`'s block**, from a leaf of `start(a)`'s loops at cut `A` (windows `w`
of `sz` bytes), the block filled: after it, `alloc2` with `Pa2`. -/
theorem to_alloc2 (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {A : Cut2} {w sz : Nat}
    (hrs : A.rs = entryRs ++ envRs ++ winRs w sz) (hdir : A.dirty = lim0) {j : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) {cc : Nat} (hlo : c.lo ≤ cc)
    (hhi : cc < c.hi) (hg : Ghosts c g cc) (hbg : BaseG c g) (hdf : st.data.df = false)
    {σ' : RtState} {bl : Nat → List Region}
    (hmid : Mid c cc σ' bl [(g 41, c.blk)] (F0 c) st.data) (hpg : PredG c g) (hlg : LoopG c g)
    (h41 : g 41 ≠ 0) (hpos : 0 < c.nn) {o : Nat} (hwo : WinOk c g w sz (g 41) o)
    (h17 : (A.envAt k g st.data).regions[17]? = some (g 41 + BitVec.ofNat 64 o, sz))
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" 571))
    (hokM : callOk2 (σWords alloc2 S) [(.rax, 42)] [] A alloc2 15 S (limW sz) [] [] = true)
    (hcvM : lim0.all (covered (σWords alloc2 S) (exOf [(.rax, 42)] []) A alloc2) = true)
    (hσA : σWords alloc2 S = σAlloc2) (hrspM : S.reg .rsp = some (.ptr 0 0))
    (hrdiM : S.reg .rdi = some n8S) (hmid1' : Mid c cc σ' bl [(g 41, c.blk)] (F0 c) st1.data)
    (hfil1 : Filled c st1.data.dmem (g 41) (c.ka cc) c.nn) :
    Eventually ρ.tr (fun st2 ↦ ∃ g', At2 k c.m0 frameSize c.Out (heap c 5) alloc2
      (Pa2 c) g' st2 ∧ g' 26 = g 26) st1 := by
  set E := A.envAt k g st.data with hE
  have h0 := region0 (B := A) (by rw [hrs]; rfl) hA
  have hn60 := hpg.nlt
  have hn64 : c.nn < 2 ^ 64 := by omega
  have e39 : E.vars 39 = BitVec.ofNat 64 c.nn := hpg.n
  have hq : (g 41, c.blk) ∈ [(g 41, c.blk)] := List.mem_singleton_self _
  have hbase : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrspM,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
    exact BitVec.add_zero _
  have hrdi : (reg st1.data .rdi).toNat = c.blk := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdiM, eval_n8 e39 hn60]
  have hPc : RtPre c.rt c.S σ' st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ CallRule st1.data :=
    ⟨he.ok.rtPre_call hmid1'.rt hbase hmid1'.kept.toRel, by rw [hrdi]; simp only [Call.blk]; omega,
      .of (by rw [hbase]; exact he.base_al) (hm.df.trans hdf)⟩
  set σ := σWords alloc2 S with hσ
  have hK : KeepsG σ = true := by rw [hσA]; rfl
  have hEb : E.base 9 = c.E.pr := by
    rw [Env.base_eq (show E.regions[9]? = some (g 24, 96) by
      show (A.regions g)[9]? = _
      rw [seg_regions (win_take hrs) g (by decide)]; rfl), hg.pr]
  obtain ⟨-, -, -, bfp, -, bst, -⟩ := pred_loads he hmid hhi hEb rfl
  refine (At2.callR hA hm hpc (hρ.malloc σ') ⟨hPc, hρ.onStk he hbase⟩ rfl (σ := σ) (res := [(.rax, 42)]) (resM := [])
    (p := 15) (lim := limW sz) (clim := []) (cp := [])
    (Rc := c.fr.rtFoot σ' st1.data (fun _ ↦ False)) hokM
    fun st2 ⟨⟨σ'', hal⟩, hdf2⟩ ↦ ?_).monoR fun st2 h ↦ ⟨_, h, (gC_keep hK rfl E st2.data 26 (by decide))⟩
  rw [hrdi] at hal
  have hk12 : Kept st1.data.dmem st2.data.dmem := hρ.kept hmid1'.rt.at'.1 hal.1
  set g2 := gC σ [(.rax, 42)] [] E st2.data with hg2
  have hkeep := gC_keep hK (res := [(.rax, 42)]) rfl E st2.data
  have hg' : Ghosts c g2 cc := hg.keep hkeep
  have v : ∀ j, j ≠ 42 → g2 j = (sv σ j).eval E := fun j hj ↦ by
    simp only [hg2, gC, List.find?, show ((42 : Nat) == j) = false from by simpa using
      (Ne.symm hj)]
  have k2 : ∀ j, j ≠ 42 → σ.lookup j = none → g2 j = g j := fun j hj hl ↦ by
    rw [v j hj]; simp only [sv, hl, Option.getD_none]; rfl
  have g41 : g2 41 = g 41 := k2 41 (by decide) (by rw [hσA]; rfl)
  have hpg' : PredG c g2 := ⟨(k2 39 (by decide) (by rw [hσA]; rfl)).trans hpg.n, hpg.nlt,
    by rw [v 108 (by decide), hσA]; exact hpg.nf,
    by rw [v 109 (by decide), hσA]; exact hpg.dnf,
    by rw [v 110 (by decide), hσA]; exact hpg.fp,
    by rw [v 111 (by decide), hσA]; exact hpg.stride⟩
  have hlg' : LoopG c g2 := ⟨(k2 47 (by decide) (by rw [hσA]; rfl)).trans hlg.steps,
    (k2 48 (by decide) (by rw [hσA]; rfl)).trans hlg.curs⟩
  have hsp : SpillG c g2 := ⟨by rw [v 106 (by decide), hσA]; exact bfp,
    by rw [v 107 (by decide), hσA]; exact bst⟩
  have hdisj := hal.1
  have hInS : ∀ xb, c.fr.RtNow σ'' (xb ++ doneBlocks bl c.lo cc) st2.data →
      (∀ b ∈ xb, ∀ i < b.2, ¬DoneFoot c cc bl (b.1 + BitVec.ofNat 64 i)) →
      (ProverAsm.Statement.TranscriptTier.Disjoint xb ∧ ∀ b ∈ xb, 0 < b.2) →
      InSeg c g2 cc xb (F0 c) st2.data := fun xb hrt hxb hxd ↦
    ⟨hlo, hhi, hg', hdf2, σ'', bl, hmid1'.call he hlo hhi hbase (fun _ h ↦ h.elim)
      (fun _ h ↦ h.elim) hal.1 hk12 hrt hxb hxd⟩
  have hfil2 : Filled c st2.data.dmem (g2 41) (c.ka cc) c.nn := by
    rw [g41]
    refine hfil1.keep fun i hi ↦ hal.1.2.2.2.1 _ fun h ↦ ?_
    have hq' : (g 41, c.blk) ∈ [(g 41, c.blk)] ++ doneBlocks bl c.lo cc :=
      List.mem_append_left _ hq
    have hib : i < c.blk := by simp only [Call.blk]; omega
    rcases h with h | h | h | h
    · exact hmid1'.rt.at'.2.1.1 _ ((hmid1'.rt.live _).mpr (.inl hq')) i hib h
    · exact ((hmid1'.rt.handed _ hq').2.2 i hib).2.2 (he.ok.scratch_sub hbase (scratch_ret h))
    · exact h
    · have := (hmid1'.rt.handed _ hq').1 i hib
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine ⟨callEff_seg he hmid1'.rt hbase hmid1'.kept (fun _ h ↦ h.elim) hal.1 hk12
      (regs_win he hrs hbg hg hhi hwo (xb := [(g 41, c.blk)] ++ doneBlocks bl c.lo cc)
        (List.mem_append_left _ hq)) (fun _ _ _ _ h ↦ h)
      (fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
    ?_, fresh2_none (by decide), ?_, ?_, ?_, ?_⟩
  · intro q hq; cases hq
  · exact fun q hq ↦ aliases_head hg' rfl (fun _ ↦ rfl) q hq
  · intro q hq
    simp only [alloc2, List.mem_singleton] at hq
    subst hq
    show (g2 39).toNat < _
    rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    exact hn60
  · intro a h
    rcases cov_loop (c := c) (A := A) (j' := 5) (g' := g2) hdir
        (fun a h ↦ covered_all (gC_gok _ _ _ _ _) hcvM h)
        (win_heapish hmid.rt hq hwo.le hwo.pos h17) a
        (by rw [List.append_nil] at h; exact h) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases hal.2 with ⟨h0', hlive⟩ | ⟨h0', hH, -, hlive⟩
    · exact ⟨cc, [(g2 41, c.blk)], by
        rw [g41]; exact hInS _ (Fr.RtNow.same hmid1'.rt hmid1'.kept.toRel hal.1 hlive.1 hal.2.2) hmid1'.xbFoot
          hmid1'.xbDisj,
        hpg', hlg', hsp, by omega, by rw [g41]; exact h41, hfil2,
        .inl ⟨h0', by rw [g41], hlive.2⟩⟩
    · have hrt2 := Fr.RtNow.alloc he.ok hmid1'.rt hmid1'.kept.toRel hal.1 hH hlive hal.2.2
      have hap : Apart (g2 42) c.blk (g2 41) c.blk := by
        rw [g41]
        have hpw : List.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) σ''.live :=
          hrt2.at'.2.1.2.1
        rw [hlive] at hpw
        exact (List.pairwise_cons.mp hpw).1 _
          ((hmid1'.rt.live _).mpr (.inl (List.mem_append_left _ hq)))
      refine ⟨cc, [(g2 42, c.blk), (g2 41, c.blk)], ?_, hpg', hlg', hsp, by omega,
        by rw [g41]; exact h41, hfil2, .inr ⟨h0', rfl, hap⟩⟩
      refine hInS _ (by rw [g41]; exact hrt2) ?_ ?_
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact handed_foot he hhi.le hmid1'.rt hmid1'.kept hH
        · rw [g41]; exact hmid1'.xbFoot _ hq
      · rw [g41]
        exact xbDisj_alloc (xb := [(g 41, c.blk)]) hrt2 (.of_eq hlive)
          (fun b hb ↦ (hmid1'.rt.live b).mpr (.inl (List.mem_append_left _ hb)))
          hmid1'.xbDisj (by simp only [Call.blk]; omega)

/-- **`start(a)`'s vector loop**: eight cursors written, then the next eight, the scalar loop for
the rest, or `malloc` of `start(b)`'s block. -/
theorem vec1_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 3) vec1 (Pv1 c) g st) : Goal k ρ c 3 g st := by
  obtain ⟨cc, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hlg, h8, h41, hx64, hxlt, hwin, hfil⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hokV, hcvV, hokO, hcvO, hokM, hcvM, hrspM, hrdiM⟩ := ok_vec1
  obtain ⟨-, wr0, wr1, wr2, -, -, hσA, -, hwrM, -⟩ := ok_loop1
  set E := vec1.envAt k g st.data with hE
  have h0 := region0 (B := vec1) rfl hA
  have hn60 := hpg.nlt
  have hn64 : c.nn < 2 ^ 64 := by omega
  set x := (g 43).toNat with hx
  have hx8 : 8 * (x / 8) = x := by omega
  have hwo : WinOk c g 44 64 (g 41) x := ⟨hwin, by simp only [Call.blk]; omega, by decide⟩
  have h17 : E.regions[17]? = some (g 41 + BitVec.ofNat 64 x, 64) := by
    rw [show 17 = 15 + 2 from rfl]
    show (vec1.regions g)[15 + 2]? = _
    rw [win_get vec1_rs g (by decide), hwin.blk]
  have hq : (g 41, c.blk) ∈ [(g 41, c.blk)] := List.mem_singleton_self _
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  have e39 : E.vars 39 = BitVec.ofNat 64 c.nn := hpg.n
  have eEnd : (Sym.bin .and .W64 (.bin .mul .W64 (.var 39) (.lit 8))
      (.lit 9223372036854775744)).eval E = BitVec.ofNat 64 (64 * (c.nn / 8)) := eval_endS e39 hn60
  have eFl : (Sym.bin .and .W64 (.var 39) (.lit 1152921504606846968)).eval E =
      BitVec.ofNat 64 (8 * (c.nn / 8)) := eval_nFloor e39 hn60
  have e64 : (Sym.bin .add .W64 (.lit 64) (.var 43)).eval E = BitVec.ofNat 64 (x + 64) := by
    show 64#64 + g 43 = _
    rw [show g 43 = BitVec.ofNat 64 x by rw [hx, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
  -- the eight cursors a leaf writes, and the block's first entries
  have hfil' : ∀ {st' : MachineState} {S : SState}, Match E S st'.data →
      (∀ j < 8, ∀ i < 8, findWrite 17 (8 * j + i) S.mem = some (laneW (8 * j), i)) →
      writesWithin S (limW 64) = true →
      Filled c st'.data.dmem (g 41) (c.ka cc) (x / 8 + 8) := fun {st'} {S} hm hw hW ↦ by
    have hs := hm.sameOutside_within hA.wf hW
    refine (filled_leaf he hmid hq h0 h17 (by simp only [Call.blk]; omega) hs
      (by omega) hfil).ext fun j hj ↦ ?_
    have hv := word_of_write hm h17 (o := 8 * j) (by omega) (hw j hj)
    rw [addr_add, show x + 8 * j = 8 * (x / 8 + j) by omega, laneW_eval] at hv
    rwa [cur_of_win he hmid hhi rfl (i0 := x / 8)
      (by rw [Env.base_eq (win_get vec1_rs g (i := 0) (by decide)), hx8]; exact hwin.steps)
      (by rw [Env.base_eq (win_get vec1_rs g (i := 1) (by decide)), hx8]; exact hwin.curs)
      hg.a (by omega)] at hv
  have hmid1 : ∀ {st' : MachineState} {S : SState}, Match E S st'.data →
      writesWithin S (limW 64) = true → Mid c cc σ' bl [(g 41, c.blk)] (F0 c) st'.data :=
    fun hm hW ↦ hmid.leaf_win he hlo hhi (hk hm) h0 h17 hq
      (fun i hi ↦ ⟨x + i, by simp only [Call.blk]; omega, addr_add _ _ _⟩)
      (hm.sameOutside_within hA.wf hW)
  have hcov : ∀ {g' : Nat → BitVec 64} {j' : Nat} {E' : Env} {D : List (Nat × Nat × Nat)},
      (∀ a, InLim E lim0 a → InLim E' D a) →
      ∀ a, InLim E (vec1.dirty ++ limW 64) a ∨ heap c 3 g a → InLim E' D a ∨ heap c j' g' a :=
    fun hfr ↦ cov_loop rfl hfr (win_heapish hmid.rt hq (by simp only [Call.blk]; omega)
      (by decide) h17)
  refine At2.walkE hρ.ok hp hA (hρ.cutW he hA vec1_rs rfl (by decide) hg hhi hmid hwo hq) wVec1 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the next eight
    have hm : Match E wVec1.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + vec1.i) := hpc
    have hne : x + 64 ≠ 64 * (c.nn / 8) := fun h ↦ by
      have := (cond_neq hc.1).mp (by rw [eEnd, e64, h])
      exact absurd this (by decide)
    set σ := byteσ (.bin .add .W64 (.lit 64) (.var 43)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, σ.lookup j = none → g' j = g j := fun j h ↦ gOf_none h E
    have g43 : g' 43 = BitVec.ofNat 64 (x + 64) := e64
    have g43n : (g' 43).toNat = x + 64 := by
      rw [g43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g44 : g' 44 = c.hd.ptr + BitVec.ofNat 64 (x + 64) := by
      rw [hg', gOf_some (e := .bin .add .W64 (.var 47) (.bin .add .W64 (.lit 64) (.var 43))) rfl,
        eval_addv, e64]
      show g 47 + _ = _
      rw [hlg.steps]
    have g45 : g' 45 = c.hc.ptr + BitVec.ofNat 64 (x + 64) := by
      rw [hg', gOf_some (e := .bin .add .W64 (.var 48) (.bin .add .W64 (.lit 64) (.var 43))) rfl,
        eval_addv, e64]
      show g 48 + _ = _
      rw [hlg.curs]
    have g41 : g' 41 = g 41 := k' 41 rfl
    have g46 : g' 46 = g' 41 + BitVec.ofNat 64 (x + 64) := by
      rw [g41, hg', gOf_some (e := .bin .add .W64 (.var 41) (.bin .add .W64 (.lit 64) (.var 43)))
        rfl, eval_addv, e64]
      rfl
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hpg' : PredG c g' := ⟨(k' 39 rfl).trans hpg.n, hpg.nlt, (k' 108 rfl).trans hpg.nf,
      (k' 109 rfl).trans hpg.dnf, (k' 110 rfl).trans hpg.fp, (k' 111 rfl).trans hpg.stride⟩
    have hlg' : LoopG c g' := ⟨(k' 47 rfl).trans hlg.steps, (k' 48 rfl).trans hlg.curs⟩
    have hxlt' : x + 64 + 64 ≤ 64 * (c.nn / 8) := by omega
    have hw : WinOk c g' 44 64 (g' 41) (x + 64) :=
      ⟨⟨g44, g45, g46⟩, by simp only [Call.blk]; omega, by decide⟩
    have hmid' := hmid1 hm (edgeOk2_within hokV)
    have hP : Pv1 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41]; exact hmid'⟩, hpg', hlg', h8,
        by rw [g41]; exact h41, by rw [g43n]; omega, by rw [g43n]; exact hxlt',
        by rw [g43n]; exact hw.win, by
          rw [g43n, g41, show (x + 64) / 8 = x / 8 + 8 by omega]
          exact hfil' hm wr0 (edgeOk2_within hokV)⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 3) vec1 (Pv1 c) g' st' :=
      hA.next hm hpc hokV
        (fresh_win he vec1_rs rfl rfl hbg2 hg2 hhi hw hmid'.rt (by rw [g41]; exact hq)
          hmid'.kept)
        (aliases_loop (B := vec1) rfl hg2 rfl (fun _ ↦ rfl) fun q hq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          have z : BitVec.ofInt 64 0 = 0#64 := rfl
          rcases hq with rfl | rfl | rfl
          · rw [Env.base_eq (win_get vec1_rs g' (i := 0) (by decide)), eval_addv]
            show g' 47 + g' 43 = g' 44 + _
            rw [g43, g44, k' 47 rfl, hlg.steps, z, BitVec.add_zero]
          · rw [Env.base_eq (win_get vec1_rs g' (i := 1) (by decide)), eval_addv]
            show g' 48 + g' 43 = g' 45 + _
            rw [g43, g45, k' 48 rfl, hlg.curs, z, BitVec.add_zero]
          · rw [Env.base_eq (win_get vec1_rs g' (i := 2) (by decide)), eval_addv]
            show g' 41 + g' 43 = g' 46 + _
            rw [g43, g46, z, BitVec.add_zero])
        (fun q hq ↦ by
          simp only [vec1, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (hcov fun a h ↦ covered_all (fun _ _ ↦ rfl) hcvV h) hP
    refine .done _ (.inr ⟨3, _, hB, μ_inner (by decide) (by decide) (by decide) (by decide) rfl
      (hkeep 26 (by decide)) ?_⟩)
    show 2 ^ 64 - (g' 43).toNat < 2 ^ 64 - (g 43).toNat
    rw [g43n, ← hx]
    omega
  · -- the scalar loop from `8 ⌊n / 8⌋`
    have hm : Match E wVec1.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + one1.i) := hpc
    have hend : x + 64 = 64 * (c.nn / 8) := by
      have := (cond_neq hc.2.1).mpr rfl
      rw [eEnd, e64] at this
      have := congrArg BitVec.toNat this
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), eq_comm] at this
    have hfl : 8 * (c.nn / 8) ≠ c.nn := fun h ↦ by
      have := (cond_neq hc.1).mp
        (by rw [eFl, show (Sym.var 39).eval E = E.vars 39 from rfl, e39, h])
      exact absurd this (by decide)
    set i := 8 * (c.nn / 8) with hi
    set σ := ((49, nFloorS) :: win1 50 nFloorS : List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, σ.lookup j = none → g' j = g j := fun j h ↦ gOf_none h E
    have hi8 : BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), show 8 % 2 ^ 64 = 8 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have g49 : g' 49 = BitVec.ofNat 64 i := eFl
    have g41 : g' 41 = g 41 := k' 41 rfl
    have g50 : g' 50 = c.hd.ptr + BitVec.ofNat 64 (8 * i) := by
      show E.vars 47 + (Sym.bin .and .W64 (.var 39) (.lit 1152921504606846968)).eval E * 8#64 = _
      rw [eFl, hi8, show E.vars 47 = g 47 from rfl, hlg.steps]
    have g51 : g' 51 = c.hc.ptr + BitVec.ofNat 64 (8 * i) := by
      show E.vars 48 + (Sym.bin .and .W64 (.var 39) (.lit 1152921504606846968)).eval E * 8#64 = _
      rw [eFl, hi8, show E.vars 48 = g 48 from rfl, hlg.curs]
    have g52 : g' 52 = g' 41 + BitVec.ofNat 64 (8 * i) := by
      show E.vars 41 + (Sym.bin .and .W64 (.var 39) (.lit 1152921504606846968)).eval E * 8#64 = _
      rw [eFl, hi8, g41]; rfl
    have hilt : i < c.nn := by omega
    have g49n : (g' 49).toNat = i := by
      rw [g49, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hpg' : PredG c g' := ⟨(k' 39 rfl).trans hpg.n, hpg.nlt, (k' 108 rfl).trans hpg.nf,
      (k' 109 rfl).trans hpg.dnf, (k' 110 rfl).trans hpg.fp, (k' 111 rfl).trans hpg.stride⟩
    have hlg' : LoopG c g' := ⟨(k' 47 rfl).trans hlg.steps, (k' 48 rfl).trans hlg.curs⟩
    have hw : WinOk c g' 50 8 (g' 41) (8 * i) :=
      ⟨⟨g50, g51, g52⟩, by simp only [Call.blk]; omega, by decide⟩
    have hmid' := hmid1 hm (edgeOk2_within hokO)
    have hP : Po1 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41]; exact hmid'⟩, hpg', hlg',
        by rw [g41]; exact h41, by rw [g49n]; exact hilt, by rw [g49n]; exact hw.win, by
          rw [g49n, g41, show i = x / 8 + 8 by omega]
          exact hfil' hm wr1 (edgeOk2_within hokO)⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 4) one1 (Po1 c) g' st' :=
      hA.next hm hpc hokO
        (fresh_win he one1_rs rfl rfl hbg2 hg2 hhi hw hmid'.rt (by rw [g41]; exact hq)
          hmid'.kept)
        (aliases_loop (B := one1) rfl hg2 rfl (fun _ ↦ rfl) fun q hq ↦ by
          simp only [winAl, List.mem_cons, List.not_mem_nil, or_false] at hq
          have z : BitVec.ofInt 64 0 = 0#64 := rfl
          rcases hq with rfl | rfl | rfl
          · rw [Env.base_eq (win_get one1_rs g' (i := 0) (by decide)), at8, eval_addm8]
            show g' 47 + g' 49 * 8#64 = g' 50 + _
            rw [g49, hi8, g50, k' 47 rfl, hlg.steps, z, BitVec.add_zero]
          · rw [Env.base_eq (win_get one1_rs g' (i := 1) (by decide)), at8, eval_addm8]
            show g' 48 + g' 49 * 8#64 = g' 51 + _
            rw [g49, hi8, g51, k' 48 rfl, hlg.curs, z, BitVec.add_zero]
          · rw [Env.base_eq (win_get one1_rs g' (i := 2) (by decide)), at8, eval_addm8]
            show g' 41 + g' 49 * 8#64 = g' 52 + _
            rw [g49, hi8, g52, z, BitVec.add_zero])
        (fun q hq ↦ by
          simp only [one1, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (hcov fun a h ↦ covered_all (fun _ _ ↦ rfl) hcvO h) hP
    exact .done _ (.inr ⟨4, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)
  · -- `malloc(8 n)` for `start(b)`'s cursors
    have hm : Match E wVec1.S2 st1.data := hm
    have hend : x + 64 = 64 * (c.nn / 8) := by
      have := (cond_neq hc.2.1).mpr rfl
      rw [eEnd, e64] at this
      have := congrArg BitVec.toNat this
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), eq_comm] at this
    have hfl : c.nn = 8 * (c.nn / 8) := by
      have := (cond_neq hc.1).mpr rfl
      rw [eFl, show (Sym.var 39).eval E = E.vars 39 from rfl, e39] at this
      have := congrArg BitVec.toNat this
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
    have hfil1 : Filled c st1.data.dmem (g 41) (c.ka cc) c.nn := by
      have := hfil' hm wr2 hwrM
      rwa [show x / 8 + 8 = c.nn by omega] at this
    exact (to_alloc2 he hρ vec1_rs rfl hA hlo hhi hg hbg hdf hmid hpg hlg h41 (by omega) hwo h17 hm hpc
      hokM hcvM hσA hrspM hrdiM (hmid1 hm hwrM) hfil1).monoR fun st2 ⟨g', h, h26⟩ ↦
        .inr ⟨5, g', h, μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) h26⟩


/-- **`start(a)`'s scalar loop**: cursor `i` written, then the next, or `malloc` of `start(b)`'s
block after the last. -/
theorem one1_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 4) one1 (Po1 c) g st) : Goal k ρ c 4 g st := by
  obtain ⟨cc, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hlg, h41, hilt, hwin, hfil⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hokO, hcvO, hokM, hcvM, hrspM, hrdiM⟩ := ok_one1
  obtain ⟨-, -, -, -, wr0, wr1, -, hσA, -, hwrM⟩ := ok_loop1
  set E := one1.envAt k g st.data with hE
  have h0 := region0 (B := one1) rfl hA
  have hn60 := hpg.nlt
  have hn64 : c.nn < 2 ^ 64 := by omega
  set i := (g 49).toNat with hi
  have hwo : WinOk c g 50 8 (g 41) (8 * i) := ⟨hwin, by simp only [Call.blk]; omega, by decide⟩
  have h17 : E.regions[17]? = some (g 41 + BitVec.ofNat 64 (8 * i), 8) := by
    show (one1.regions g)[15 + 2]? = _
    rw [win_get one1_rs g (by decide), hwin.blk]
  have hq : (g 41, c.blk) ∈ [(g 41, c.blk)] := List.mem_singleton_self _
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  have e39 : E.vars 39 = BitVec.ofNat 64 c.nn := hpg.n
  have e1 : (Sym.bin .add .W64 (.var 49) (.lit 1)).eval E = BitVec.ofNat 64 (i + 1) := by
    rw [← inc, eval_inc]
    show g 49 + 1#64 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← hi]
  -- the cursor a leaf writes, and the block's first entries
  have hfil' : ∀ {st' : MachineState} {S : SState}, Match E S st'.data →
      (∀ j < 8, findWrite 17 j S.mem = some (oneW, j)) →
      writesWithin S (limW 8) = true →
      Filled c st'.data.dmem (g 41) (c.ka cc) (i + 1) := fun {st'} {S} hm hw hW ↦ by
    have hs := hm.sameOutside_within hA.wf hW
    refine (filled_leaf he hmid hq h0 h17 (by simp only [Call.blk]; omega) hs
      (Nat.le_refl _) hfil).push ?_
    have hv := word_of_write hm h17 (o := 0) (by decide) (fun j hj ↦ by
      rw [Nat.zero_add]; exact hw j hj)
    rw [addr_add, Nat.add_zero, oneW_eval] at hv
    have := cur_of_win he hmid hhi rfl (i0 := i) (j := 0)
      (Env.base_eq (show E.regions[15]? = _ from win_get one1_rs g (i := 0) (by decide)) |>.trans
        hwin.steps)
      (Env.base_eq (show E.regions[16]? = _ from win_get one1_rs g (i := 1) (by decide)) |>.trans
        hwin.curs)
      hg.a (by omega)
    rw [Nat.mul_zero, Nat.add_zero] at this
    rwa [this] at hv
  have hmid1 : ∀ {st' : MachineState} {S : SState}, Match E S st'.data →
      writesWithin S (limW 8) = true → Mid c cc σ' bl [(g 41, c.blk)] (F0 c) st'.data :=
    fun hm hW ↦ hmid.leaf_win he hlo hhi (hk hm) h0 h17 hq
      (fun j hj ↦ ⟨8 * i + j, by simp only [Call.blk]; omega, addr_add _ _ _⟩)
      (hm.sameOutside_within hA.wf hW)
  refine At2.walkE hρ.ok hp hA (hρ.cutW he hA one1_rs rfl (by decide) hg hhi hmid hwo hq) wOne1 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the next cursor
    have hm : Match E wOne1.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + one1.i) := hpc
    have hne : i + 1 ≠ c.nn := fun h ↦ by
      have := (cond_neq hc.1).mp (by rw [show (Sym.var 39).eval E = E.vars 39 from rfl, e39, e1, h])
      exact absurd this (by decide)
    have hW := edgeOk2_within hokO
    set σ := ((49, inc 49) :: win1 50 (inc 49) : List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, σ.lookup j = none → g' j = g j := fun j h ↦ gOf_none h E
    have hi8 : BitVec.ofNat 64 (i + 1) * 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega), show 8 % 2 ^ 64 = 8 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have g49 : g' 49 = BitVec.ofNat 64 (i + 1) := e1
    have g49n : (g' 49).toNat = i + 1 := by
      rw [g49, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g41 : g' 41 = g 41 := k' 41 rfl
    have g50 : g' 50 = c.hd.ptr + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hg', gOf_some (e := .bin .add .W64 (.var 47) (.bin .mul .W64 (.bin .add .W64 (.var 49) (.lit 1)) (.lit 8))) rfl,
        eval_addm8, e1, hi8]
      show g 47 + _ = _
      rw [hlg.steps]
    have g51 : g' 51 = c.hc.ptr + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hg', gOf_some (e := .bin .add .W64 (.var 48) (.bin .mul .W64 (.bin .add .W64 (.var 49) (.lit 1)) (.lit 8))) rfl,
        eval_addm8, e1, hi8]
      show g 48 + _ = _
      rw [hlg.curs]
    have g52 : g' 52 = g' 41 + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [g41, hg', gOf_some (e := .bin .add .W64 (.var 41) (.bin .mul .W64 (.bin .add .W64 (.var 49) (.lit 1)) (.lit 8)))
        rfl, eval_addm8, e1, hi8]
      rfl
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hpg' : PredG c g' := ⟨(k' 39 rfl).trans hpg.n, hpg.nlt, (k' 108 rfl).trans hpg.nf,
      (k' 109 rfl).trans hpg.dnf, (k' 110 rfl).trans hpg.fp, (k' 111 rfl).trans hpg.stride⟩
    have hlg' : LoopG c g' := ⟨(k' 47 rfl).trans hlg.steps, (k' 48 rfl).trans hlg.curs⟩
    have hw : WinOk c g' 50 8 (g' 41) (8 * (i + 1)) :=
      ⟨⟨g50, g51, g52⟩, by simp only [Call.blk]; omega, by decide⟩
    have hmid' := hmid1 hm hW
    have hP : Po1 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41]; exact hmid'⟩, hpg', hlg',
        by rw [g41]; exact h41, by rw [g49n]; omega, by rw [g49n]; exact hw.win, by
          rw [g49n, g41]; exact hfil' hm wr0 hW⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 4) one1 (Po1 c) g' st' :=
      hA.next hm hpc hokO
        (fresh_win he one1_rs rfl rfl hbg2 hg2 hhi hw hmid'.rt (by rw [g41]; exact hq)
          hmid'.kept)
        (aliases_loop (B := one1) rfl hg2 rfl (fun _ ↦ rfl) fun q hq ↦ by
          simp only [winAl, List.mem_cons, List.not_mem_nil, or_false] at hq
          have z : BitVec.ofInt 64 0 = 0#64 := rfl
          rcases hq with rfl | rfl | rfl
          · rw [Env.base_eq (win_get one1_rs g' (i := 0) (by decide)), at8, eval_addm8]
            show g' 47 + g' 49 * 8#64 = g' 50 + _
            rw [g49, hi8, g50, k' 47 rfl, hlg.steps, z, BitVec.add_zero]
          · rw [Env.base_eq (win_get one1_rs g' (i := 1) (by decide)), at8, eval_addm8]
            show g' 48 + g' 49 * 8#64 = g' 51 + _
            rw [g49, hi8, g51, k' 48 rfl, hlg.curs, z, BitVec.add_zero]
          · rw [Env.base_eq (win_get one1_rs g' (i := 2) (by decide)), at8, eval_addm8]
            show g' 41 + g' 49 * 8#64 = g' 52 + _
            rw [g49, hi8, g52, z, BitVec.add_zero])
        (fun q hq ↦ by
          simp only [one1, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (cov_loop rfl (fun a h ↦ covered_all (fun _ _ ↦ rfl) hcvO h)
          (win_heapish hmid.rt hq hwo.le hwo.pos h17)) hP
    refine .done _ (.inr ⟨4, _, hB, μ_inner (by decide) (by decide) (by decide) (by decide) rfl
      (hkeep 26 (by decide)) ?_⟩)
    show 2 ^ 64 - (g' 49).toNat < 2 ^ 64 - (g 49).toNat
    rw [g49n, ← hi]
    omega
  · -- `malloc(8 n)` for `start(b)`'s cursors, after the last
    have hm : Match E wOne1.S1 st1.data := hm
    have heq : i + 1 = c.nn := by
      have := (cond_neq hc.1).mpr rfl
      rw [show (Sym.var 39).eval E = E.vars 39 from rfl, e39, e1] at this
      have := congrArg BitVec.toNat this
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), eq_comm] at this
    have hfil1 : Filled c st1.data.dmem (g 41) (c.ka cc) c.nn := by
      have := hfil' hm wr1 hwrM
      rwa [heq] at this
    exact (to_alloc2 he hρ one1_rs rfl hA hlo hhi hg hbg hdf hmid hpg hlg h41 (by omega) hwo h17
      hm hpc hokM hcvM hσA hrspM hrdiM (hmid1 hm hwrM) hfil1).monoR fun st2 ⟨g', h, h26⟩ ↦
        .inr ⟨5, g', h, μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) h26⟩

end

end ProverX64V3Clmul.Execute.SegRun.Worker
