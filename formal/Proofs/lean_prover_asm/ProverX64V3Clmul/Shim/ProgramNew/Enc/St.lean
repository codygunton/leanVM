module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.WalkSt
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Edge
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Tup

/-!
# The stores and the dispatch

At `st` (`Pst`: `Core`, the tuple's twelve words in ghosts `80` on, their addresses in ghosts `92`
on) the twelve stores write instruction `pc`'s tuple into the stacked words (`store_leaf`), then:

- a failed bounds check (`.LBB188_327`) is dead: the index `(3 + k) n + pc` is below `16 n`
  (`boundFail_false`, `linN_eval`);
- after the last instruction (`lastC`), `valid0`;
- otherwise the next instruction, `nx` (`Pnx`), whose dispatch through `.LJTI188_0` (`nx_step`) goes
  to its arm (`arm_dispatch`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)
open ProverAsm.Model.Shim (encode gPowWord)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-! ## Arithmetic -/

/-- **`linN`'s sums** are their values: `a n + b pc`. -/
theorem linN_eval [Kraken.Labels] {env : Env} {n pc : Nat}
    (h32 : env.vars 32 = BitVec.ofNat 64 pc)
    (hm : ∀ i (h : i < encMult.length), i ≠ 8 →
      env.vars (40 + i) = BitVec.ofNat 64 (encMult[i] * n)) :
    ∀ (x : Sym) {a b : Nat}, linN x = some (a, b) → x.eval env = BitVec.ofNat 64 (a * n + b * pc)
  | .var q, a, b, h => by
    unfold linN at h
    split at h
    · rename_i hq
      cases h
      subst hq
      show env.vars 32 = _
      rw [h32]
      congr 1
      omega
    · split at h
      · rename_i _ hq
        cases h
        obtain ⟨h1, h2, h3⟩ := hq
        have hi : q - 40 < encMult.length := by simp [encMult]; omega
        show env.vars q = _
        rw [List.getD_eq_getElem _ _ hi]
        have hq' : q = 40 + (q - 40) := by omega
        conv_lhs => rw [hq']
        rw [hm _ hi (by omega)]
        congr 1
        omega
      · cases h
  | .bin op w x y, a, b, h => by
    unfold linN at h
    split at h
    · rename_i heq
      cases heq
    · rename_i x' y' heq
      cases heq
      split at h
      · rename_i a1 b1 a2 b2 hx hy
        cases h
        show BinOp.apply .add .W64 (x.eval env) (y.eval env) = _
        rw [linN_eval h32 hm x hx, linN_eval h32 hm y hy]
        simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.natCast_eq_ofNat, Nat.cast_add,
          Nat.cast_mul]
        ring
      · cases h
    · rename_i x' c heq
      cases heq
      cases hx : linN x with
      | none => rw [hx] at h; cases h
      | some p =>
        rw [hx] at h
        cases h
        show BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 c) = _
        rw [linN_eval h32 hm x hx]
        simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.natCast_eq_ofNat, Nat.cast_add,
          Nat.cast_mul]
        ring
    · cases h
  | .lit _, _, _, h | .reg _, _, _, h | .ptr _ _, _, _, h | .label _, _, _, h
  | .load _ _ _, _, _, h | .loadx _ _ _ _, _, _, h | .retAddr, _, _, h | .vreg _ _, _, _, h
  | .un _ _ _, _, _, h | .tern _ _ _ _ _, _, _, h | .ite _ _ _, _, _, h => by
    simp [linN] at h

/-- **A failed bounds check is refuted** when every index `a n + pc` (`a < 16`) is below ghost `40`. -/
theorem boundFail_false [Kraken.Labels] {env : Env} {c : SBool × Bool} (h : boundFail c = true)
    (H : ∀ x a, linN x = some (a, 1) → a < 16 → BitVec.ult (x.eval env) (env.vars 40) = true) :
    c.1.eval env ≠ c.2 := by
  obtain ⟨c1, c2⟩ := c
  simp only [boundFail, Bool.and_eq_true] at h
  obtain ⟨rfl, h⟩ := h
  split at h
  · rename_i x
    split at h
    · rename_i a hx
      have hu := H x a hx (by simpa using h)
      show (!CmpOp.apply .ult .W64 (x.eval env) (env.vars 40)) ≠ true
      simp [CmpOp.apply, hu]
    · cases h
  · cases h

/-- `addq $-48` on `48 (m + 1)`. -/
theorem dec48 (m : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551568) (BitVec.ofNat 64 (48 * (m + 1))) =
      BitVec.ofNat 64 (48 * m) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 18446744073709551568 = -48#64 from rfl,
    show 48 * (m + 1) = 48 * m + 48 by ring, BitVec.ofNat_add]
  ring

/-- **The last instruction's test**: `48 (n - pc) - 48 = 0` exactly at `n = pc + 1`. -/
theorem lastC_eval [Kraken.Labels] {env : Env} {n pc : Nat} (hpc : pc < n) (hn : n < 2 ^ 57)
    (h34 : env.vars 34 = BitVec.ofNat 64 (48 * (n - pc))) :
    lastC.eval env = decide (n = pc + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, n - pc = m + 1 := ⟨n - pc - 1, by omega⟩
  have hlt : 48 * m < 2 ^ 64 := by
    have : m < 2 ^ 57 := by omega
    calc 48 * m < 48 * 2 ^ 57 := by omega
      _ ≤ 2 ^ 64 := by norm_num
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551568)
    (env.vars 34)) (BitVec.ofNat 64 0) = _
  rw [h34, hm, dec48]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    simp at this
    omega
  · intro h
    obtain rfl : m = 0 := by omega
    rfl

/-- The tag's zero extension. -/
theorem tag_eval {t : Nat} (ht : t < 6) :
    (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 t)).toNat = t := by
  interval_cases t <;> decide

theorem opTag_lt (op : Op) : opTag op < 6 := by
  cases op <;> simp [opTag]

/-- An instruction's tag is its byte `0`. -/
theorem opTag_byte {d : DataMem} {a : BitVec 64} {op : Op} (h : OpAt d a op) :
    byteAt d a 0 = opTag op := by
  cases op <;> exact h.1

/-- `(3 + k) n + pc`, the stacked word of tuple word `k`, is below `16 n`. -/
theorem word_lt {n pc k : Nat} (hpc : pc < n) (hk : k < 12) : (3 + k) * n + pc < 16 * n := by
  have := Nat.mul_le_mul_right n (show 3 + k + 1 ≤ 16 by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem elemAddr_toNat (p : BitVec 64) (j : Nat) :
    elemAddr p.toNat 8 j = p + BitVec.ofNat 64 (8 * j) := by
  unfold elemAddr
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The writes of `pcWrites` are at `(3 + i) n + pc` only. -/
theorem lookup_pcWrites_none {n pc j : Nat} (t : List Nat) (h : ∀ i < 12, (3 + i) * n + pc ≠ j) :
    (pcWrites n pc t).lookup j = none := by
  refine List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr fun he => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact h i (List.mem_range.mp hi) he.symm

/-! ## The facts -/

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- The stores' addresses: ghost `92 + k` the stacked word `(3 + k) n + pc`. -/
def StAddrs (pc : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ k < 12, g (92 + k) = g 31 + BitVec.ofNat 64 (8 * ((3 + k) * r.prog.length + pc))

/-- **At the stores** of instruction `pc`: `Core`, the tuple's twelve words, their addresses, `TABLES`
built. -/
def Pst (pc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ j, Core rt r pc j g d) ∧ Tup r pc (List.range 12) g ∧ StAddrs r pc g ∧ Built d

/-- **At the next instruction's dispatch** (`nx`): ghost `32` still `pc`, `Core` of instruction
`pc + 1` with ghost `32` its index. -/
def Pnx (pc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 32 = BitVec.ofNat 64 pc ∧
    ∃ j, Core rt r (pc + 1) j (Function.update g 32 (BitVec.ofNat 64 (pc + 1))) d

end

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- The stacked buffer of `Core`: not wrapping, each byte the runtime's or not data memory at the
entry. -/
theorem core_stk {pc j : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : Core rt r pc j g d) :
    NoWrap (g 31) (128 * r.prog.length) ∧ ∀ i < 128 * r.prog.length,
      r.σ0.own (g 31 + BitVec.ofNat 64 i) ∨ Unm r.m0 (g 31 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, ⟨-, σ, hrt, -, -, -, how, -⟩, -⟩ := h
  obtain ⟨-, hlive, hprov⟩ := how.2 _ (List.mem_singleton_self _)
  exact ⟨(hrt.2.1.1.2.2 _ hlive).2.1, hprov⟩

/-- **`Core` of the next instruction**: the loop's ghosts kept but `32`, `34`, `35`, which move
to instruction `pc + 1`; the runtime and the stacked words after instruction `pc`. -/
theorem core_succ {pc j : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : Core rt r pc j g d) (hn : pc + 1 < r.prog.length)
    (hg : ∀ q, 30 ≤ q → q < 56 → q ≠ 32 → q ≠ 34 → q ≠ 35 → g' q = g q)
    (h32 : g' 32 = BitVec.ofNat 64 (pc + 1))
    (h34 : g' 34 = BitVec.ofNat 64 (48 * (r.prog.length - (pc + 1))))
    (h35 : g' 35 = g 35 + 48#64)
    (hrt : RtIn (0 < pc + 1) rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] d')
    (hws : WordsAt d'.dmem (g 31).toNat
      (stackedUpTo r.prog.length (pc + 1) (tuplesOf (r.prog.take (pc + 1)))).toList) :
    Core rt r (pc + 1) (opTag r.prog[pc + 1]) g' d' := by
  obtain ⟨-, -, -, -, h35o, ⟨hn0, hn1, hal, h30, h33, h36, hmul, h48⟩, -, -⟩ := h
  have e : ∀ q, 30 ≤ q → q < 56 → q ≠ 32 → q ≠ 34 → q ≠ 35 → g' q = g q := hg
  have e31 := e 31 (by omega) (by omega) (by omega) (by omega) (by omega)
  have e33 := e 33 (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨hn, rfl, h32, h34, ?_, ⟨hn0, hn1, by rw [e31]; exact hal,
    (e 30 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h30, e33.trans h33,
    (e 36 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h36,
    fun i hi h8 => (e (40 + i) (by omega) (by simp [encMult] at hi; omega) (by omega) (by omega)
      (by omega)).trans (hmul i hi h8),
    by rw [e 48 (by omega) (by omega) (by omega) (by omega) (by omega), e31]; exact h48⟩,
    by rw [e31]; exact hrt, by rw [e31]; exact hws⟩
  rw [h35, e33, h35o, BitVec.add_assoc, show 48 * (pc + 1) = 48 * pc + 48 by ring, BitVec.ofNat_add]

end

/-! ## The stores' cut -/

theorem st_rs {k : Nat} (hk : k < 12) : st.rs[12 + k]? = some (92 + k, 8) := by
  interval_cases k <;> rfl

/-- A region of `st` from `12` on is a stored word's. -/
theorem st_region {g : Nat → BitVec 64} {q : Nat} {b : BitVec 64} {n : Nat}
    (hb : (st.regions g)[q]? = some (b, n)) (hq : 12 ≤ q) :
    ∃ k < 12, q = 12 + k ∧ b = g (92 + k) ∧ n = 8 := by
  have hlt := regions_lt (B := st.toCut) hb
  have hlen : st.rs.length = 24 := rfl
  obtain ⟨k, rfl⟩ : ∃ k, q = 12 + k := ⟨q - 12, by omega⟩
  have hk : k < 12 := by omega
  rw [Cut.regions_get, st_rs hk] at hb
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨k, hk, rfl, hb.1.symm, hb.2.symm⟩

/-- The ranges of `st`'s dirty list and of the stores' writes from region `12` on are words. -/
theorem st_lim_words : ∀ q ∈ st.dirty ++ limSt, 12 ≤ q.1 → q.2.2 ≤ 8 := by
  decide

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
/-- A byte of a stored word is the stacked buffer's. -/
theorem stored_byte {pc : Nat} {g : Nat → BitVec 64} (hadr : StAddrs r pc g) {k : Nat}
    (hk : k < 12) {a : BitVec 64} (h1 : (g (92 + k)).toNat ≤ a.toNat)
    (h2 : a.toNat < (g (92 + k)).toNat + 8) :
    ∃ t < 8, a = g 31 + BitVec.ofNat 64 (8 * ((3 + k) * r.prog.length + pc) + t) := by
  obtain ⟨t, ht, rfl⟩ := addr_of_range h1 h2
  exact ⟨t, ht, by rw [hadr k hk, Repr.addr_add]⟩

/-- **The stores' leaf**: the runtime, and the stacked words after instruction `pc`; the bytes the
function only reads kept. -/
theorem store_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {s s' : MachineState} (hA : r.At S st (Pst rt r pc) g s) {Sy : SState}
    (hm : Match (st.envAt r.k g s.data) Sy s'.data) (hw : writesWithin Sy limSt = true)
    (hsto : storesOk Sy = true) :
    RtIn Tb rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] s'.data ∧
      WordsAt s'.data.dmem (g 31).toNat
        (stackedUpTo r.prog.length (pc + 1) (tuplesOf (r.prog.take (pc + 1)))).toList ∧
      ∀ a, Mine r.σ0 S r.m0 a → s'.data.dmem.get? a = s.data.dmem.get? a := by
  have hpre := hr.2
  obtain ⟨⟨j, hcore⟩, htup, hadr, hbt⟩ := hA.p
  obtain ⟨hnw, hprov⟩ := core_stk hcore
  obtain ⟨hpc, -, -, -, -, -, hrt, hws⟩ := hcore
  have hrt' := hrt
  obtain ⟨-, σ, -, -, -, -, how, -⟩ := hrt'
  have hop : r.prog[pc]? = some r.prog[pc] := List.getElem?_eq_getElem hpc
  have hs : SameOutside s.data.dmem s'.data.dmem (InLim (st.envAt r.k g s.data) limSt) :=
    hm.sameOutside_within hA.wf hw
  -- a written byte: the frame's or a stored word's
  have hR : ∀ a, InLim (st.envAt r.k g s.data) limSt a → FrameB r.m0 a ∨
      ∃ k < 12, ∃ t < 8,
        a = g 31 + BitVec.ofNat 64 (8 * ((3 + k) * r.prog.length + pc) + t) := by
    intro a ha
    rcases inLim_append.mp ha with h | h
    · exact .inl (inLim_frame hpre hS hA rfl rfl h)
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      have hk' := List.mem_range.mp hk
      have hb' : (st.regions g)[12 + k]? = some (b, sz) := hb
      rw [Cut.regions_get, st_rs hk'] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inr ⟨k, hk', stored_byte hadr hk' (by dsimp only at h1; omega) h2⟩
  have hwl : ∀ k < 12, 8 * ((3 + k) * r.prog.length + pc) + 8 ≤ 128 * r.prog.length :=
    fun k hk => by have := word_lt hpc hk; omega
  refine ⟨RtIn.frame2 hpre hS (hrt.built (gPowBlocks_ne_nil hbt)) hs (hm.kept_ro hA.wf) hm.df fun a ha =>
      (hR a ha).imp id fun ⟨k, hk, t, ht, he⟩ =>
        ⟨_, List.mem_singleton_self _, _, by have := hwl k hk; omega, he⟩, ?_,
    fun a hmine => hs a fun ha => ?_⟩
  rotate_left
  · rcases hR a ha with hf | ⟨k, hk, t, ht, rfl⟩
    · exact hmine.2.2 (frame_stack hpre hS hf.1 hf.2)
    · exact (hprov _ (by have := hwl k hk; omega)).elim hmine.2.1 hmine.not_unm
  -- the stacked words
  intro w hw'
  have hlen : (stackedUpTo r.prog.length (pc + 1) (tuplesOf (r.prog.take (pc + 1)))).toList.length =
      16 * r.prog.length := by rw [Array.length_toList, size_stackedUpTo]
  have hlen0 : (stackedUpTo r.prog.length pc (tuplesOf (r.prog.take pc))).toList.length =
      16 * r.prog.length := by rw [Array.length_toList, size_stackedUpTo]
  have hwn : w < 16 * r.prog.length := hlen ▸ hw'
  have hval : (stackedUpTo r.prog.length (pc + 1) (tuplesOf (r.prog.take (pc + 1)))).toList[w] =
      ((pcWrites r.prog.length pc (tupOf r.prog[pc])).lookup w).getD
        ((stackedUpTo r.prog.length pc (tuplesOf (r.prog.take pc)))[w]?.getD 0) := by
    have h1 := stackedUpTo_succ_getElem? r.prog hpc w
    simp only [hwn, ↓reduceIte] at h1
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem hw'] at h1
    exact Option.some.inj h1
  rw [elemAddr_toNat]
  have hu : ∀ {d : DataMem} {a : BitVec 64}, u64At d a 0 = wordOf d a 8 := fun {d a} => by
    unfold u64At
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  by_cases hk : ∃ k < 12, w = (3 + k) * r.prog.length + pc
  · -- a stored word: tuple word `k`
    obtain ⟨k, hk, rfl⟩ := hk
    rw [hval, lookup_pcWrites hpc _ hk, Option.getD_some, hu]
    have hv := tupOf_lt r.prog[pc] k
    have hreg : (st.envAt r.k g s.data).regions[12 + k]? = some (g (92 + k), 8) := by
      show (st.regions g)[12 + k]? = _
      rw [Cut.regions_get, st_rs hk]
      rfl
    have hW : WordAt s'.data.dmem (g (92 + k)) 8 ((tupOf r.prog[pc]).getD k 0) :=
      ProverAsm.Runtime.wordAt_of_digits (lt_of_lt_of_eq hv (by norm_num)) fun t ht => by
        rw [hm.mem _ _ _ hreg t ht]
        unfold memByte
        simp only [storesOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hsto
        rw [hsto k hk t ht]
        show some (byteOf (g (80 + k)) t) = _
        rw [htup _ hop k (List.mem_range.mpr hk), ProverAsm.Bus.X64.byteOf_ofNat hv]
    rw [← hadr k hk]
    exact ⟨hW.1, hW.2⟩
  · -- a word of an earlier instruction's, or zero: unchanged
    simp only [not_exists, not_and] at hk
    rw [hval, lookup_pcWrites_none _ fun i hi he => hk i hi he.symm, Option.getD_none, hu,
      Array.getElem?_eq_getElem (by rw [size_stackedUpTo]; exact hwn), Option.getD_some]
    obtain ⟨hmap, hold⟩ := hws w (by rw [hlen0]; exact hwn)
    rw [elemAddr_toNat] at hmap
    rw [elemAddr_toNat, hu] at hold
    have hsame : ∀ i < 8, s'.data.dmem.get? (g 31 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i) =
        s.data.dmem.get? (g 31 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i) := fun i hi =>
      hs _ fun ha => by
        rw [Repr.addr_add] at ha
        rcases hR _ ha with hf | ⟨k, hk', t, ht, he⟩
        · exact nb_not_frame hpre hS how ⟨_, List.mem_singleton_self _, 8 * w + i, by omega, rfl⟩ hf
        · have hl := hwl k hk'
          have := congrArg BitVec.toNat he
          unfold NoWrap at hnw
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
          exact hk k hk' (by omega)
    refine ⟨fun i hi => by rw [hsame i hi]; exact hmap i hi, ?_⟩
    rw [← Array.getElem_toList (h := by rw [hlen0]; exact hwn), ← hold]
    exact ProverX64V3Clmul.Shim.ProgramNew.wordOf_eq hsame

/-- The bytes `st` may have changed and the stores wrote: `B`'s dirty ranges where the check
covers them, the stacked buffer's (handed out since the entry) from region `12` on. -/
theorem st_cov {pc : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : r.At S st (Pst rt r pc) g s) {σ : List (Nat × Sym)} {B : Cut2} {d' : MachineData}
    (hchk : (st.dirty ++ limSt).all (fun q ↦ 12 ≤ q.1 || covered σ [] st B q) = true)
    (a : BitVec 64)
    (h : InLim (st.envAt r.k g s.data) (st.dirty ++ limSt) a ∨ Hp r.σ0 r.m0 g a) :
    InLim (B.envAt r.k (gOf σ (st.envAt r.k g s.data)) d') B.dirty a ∨
      Hp r.σ0 r.m0 (gOf σ (st.envAt r.k g s.data)) a := by
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · have hc := List.all_eq_true.mp hchk q hq
    by_cases h12 : 12 ≤ q.1
    · right
      obtain ⟨⟨j, hcore⟩, -, hadr, -⟩ := hA.p
      have hpc := hcore.1
      obtain ⟨-, hprov⟩ := core_stk hcore
      obtain ⟨k, hk, -, rfl, rfl⟩ := st_region hb h12
      have h8 := st_lim_words q hq h12
      obtain ⟨t, ht, rfl⟩ := stored_byte (a := a) hadr hk (by omega) (by omega)
      have := word_lt hpc hk
      exact hprov _ (by omega)
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      exact .inl (covered_spec (ex := []) (fun _ _ => rfl) (hc.resolve_left h12)
        ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · exact .inr h

/-- An instruction byte is a byte of the compiled program's blocks. -/
theorem instr_inCbl (hr : r.Ok rt S) {pc : Nat} (hpc : pc < r.prog.length) {g : Nat → BitVec 64}
    (h33 : g 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8)) (h35 : g 35 = g 33 + BitVec.ofNat 64 (48 * pc))
    {o : Nat} (ho : o < 48) : InRegions r.cbl (g 35 + BitVec.ofNat 64 o) := by
  have hpre := hr.2
  obtain ⟨hmem, -, -, -⟩ := prog_block hr (by omega)
  obtain ⟨he, hlt⟩ := instr_byte hr hpc h33 h35 ho
  rw [he]
  have hnwb := ((pre_rt hpre).2.2.1.2.2 _ (hpre.2.2.2.2.2.2.2.2.2.1 _ hmem)).2.1
  unfold NoWrap at hnwb
  dsimp only at hnwb
  exact ⟨_, hmem, (inRange_iff hnwb).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)⟩

/-- **The next instruction is a new region of `nx`**: data memory, not wrapping, apart from the
frame, the slot and `TABLES`, the function's to read. -/
theorem fresh_nx (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} (hpc : pc < r.prog.length)
    {g' : Nat → BitVec 64} {d : MachineData} (hk : KeptRel (rtRel r.σ0.own) r.m0.dmem d.dmem)
    (h17 : g' 17 = rspOf r.m0 - BitVec.ofNat 64 fsz) (h5 : g' 5 = reg r.m0 .rdi)
    (h23 : g' 23 = addrOf gPowTablesLabel) (h33 : g' 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8))
    (h35 : g' 35 = g' 33 + BitVec.ofNat 64 (48 * pc)) :
    Fresh2 r.m0 d (Out r.σ0 S r.m0) nx g' 11 := by
  have hpre := hr.2
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  intro q hq b n hb
  have hlt := regions_lt (B := nx.toCut) hb
  have hlen : nx.rs.length = 12 := rfl
  obtain rfl : q = 11 := by omega
  rw [Cut.regions_get] at hb
  simp only [show nx.rs[11]? = some (35, 48) from rfl, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hmine : ∀ o < 48, Mine r.σ0 S r.m0 (g' 35 + BitVec.ofNat 64 o) := fun o ho =>
    (instr_mine hr hpc h33 h35 ho).1
  obtain ⟨hmem, hle, -, -⟩ := prog_block hr (by omega)
  obtain ⟨he0, hlt0⟩ := instr_byte hr hpc h33 h35 (o := 0) (by omega)
  have hnwb := ((pre_rt hpre).2.2.1.2.2 _ (hpre.2.2.2.2.2.2.2.2.2.1 _ hmem)).2.1
  unfold NoWrap at hnwb
  dsimp only at hnwb
  have hnw : NoWrap (g' 35) 48 := by
    have := toNat_add_ofNat (BitVec.ofNat 64 (bsWord r.cbs 8 8)) (48 * pc + 0) (by omega)
    rw [← he0, show g' 35 + BitVec.ofNat 64 0 = g' 35 from BitVec.add_zero _] at this
    unfold NoWrap
    omega
  refine ⟨fun i hi => hk.getRt (hmine i hi).2.1 (hmine i hi).1, hnw, fun r2 b2 n2 hne hb2 hro => ?_,
    fun _ i hi => (hmine i hi).not_out hpre, fun h => absurd h (by simp [nx, mk])⟩
  have hro2 : r2 ∉ nx.ro := hro.resolve_left (by decide)
  have hlt2 := regions_lt (B := nx.toCut) hb2
  have hr2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 8 := by
    rw [hlen] at hlt2
    revert hro2
    interval_cases r2 <;> decide
  have hb2' : (nx.regions g')[r2]? = some (b2, n2) := hb2
  refine Classical.byContradiction fun hap => ?_
  have hn2 : 0 < n2 := by
    rcases hr2 with rfl | rfl | rfl <;>
    · rw [Cut.regions_get] at hb2'
      simp only [nx, mk, baseRs, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'
      omega
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn2 hap
  obtain ⟨t, ht, rfl⟩ := addr_of_range h1 h2
  have hin := instr_inCbl hr hpc h33 h35 ht
  rcases hr2 with rfl | rfl | rfl
  all_goals rw [Cut.regions_get] at hb2'
  all_goals simp only [nx, mk, baseRs, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'
  all_goals obtain ⟨rfl, rfl⟩ := hb2'
  · rw [h17, toNat_sub_ofNat (by omega)] at h3 h4
    exact (hmine t ht).2.2 (frame_stack hpre hS h3 (by omega))
  · obtain ⟨u, hu, hue⟩ := addr_of_range h3 h4
    rw [show g' Reg64.rdi.idx = g' 5 from rfl, h5] at hue
    exact obj_not_cbl hpre (q := (reg r.m0 .rdi, 216)) (.inl rfl) hu (hue ▸ hin)
  · obtain ⟨u, hu, hue⟩ := addr_of_range h3 h4
    rw [h23] at hue
    exact (tables_safe hpre hu).2 (hue ▸ hin)

/-- The next instruction's tag, read through `tagSym` where region `11` is the instruction in
memory that keeps the function's bytes. -/
theorem tag_of {pc : Nat} (hr : r.Ok rt S) (hpc : pc < r.prog.length) {env : Env}
    {g : Nat → BitVec 64} (hb : env.base 11 = g 35)
    (hkeep : ∀ a, Mine r.σ0 S r.m0 a → ¬InRange (addrOf gPowTablesLabel) 56 a →
      env.mem0.get? a = r.m0.dmem.get? a)
    (h33 : g 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8)) (h35 : g 35 = g 33 + BitVec.ofNat 64 (48 * pc)) :
    (tagSym.eval env).toNat = opTag r.prog[pc] := by
  show (UnOp.apply (.zext .W8) .W32 (env.load 11 0 1)).toNat = _
  rw [env_load, hb, instr_word hr hkeep hpc h33 h35 (by omega), wordOf_one]
  have := opTag_byte (instr_opAt hr hpc)
  unfold ProverX64V3Clmul.Shim.DecodeOp.byteAt at this
  rw [this]
  exact tag_eval (opTag_lt _)

/-! ## The steps -/

/-- **From the stores**: to the next instruction's dispatch (`nx`) or, past the last instruction,
to `valid0`; the failed bounds checks are dead. -/
theorem st_step (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {s : MachineState} (hA : r.At S st (Pst rt r pc) g s) :
    Eventually (step1 Host.exe)
      (fun s' ↦ r.In S nx (Pnx rt r pc) s' ∨ r.In S valid0 (PValid0 rt r) s') s := by
  have hpre := hr.2
  obtain ⟨lv, hw, hall⟩ := st_ok
  refine walk_leaves hr hA hw hall fun lf hlf s' ⟨hm, hc, hstop⟩ => ?_
  obtain ⟨⟨j, hcore⟩, htup, hadr, -⟩ := hA.p
  have hcore' := hcore
  obtain ⟨hpc, -, h32, h34, h35, hG, hrt, hws⟩ := hcore'
  have hG' := hG
  obtain ⟨hn0, hn1, hal, h30, h33, h36, hmul, h48⟩ := hG'
  have h40 : g 40 = BitVec.ofNat 64 (16 * r.prog.length) := hmul 0 (by decide) (by decide)
  have hlast := lastC_eval (env := st.envAt r.k g s.data) hpc hn1 h34
  simp only [stLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hlf
  rcases hlf with (⟨-, hbf⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · -- a failed bounds check: refuted
    exfalso
    obtain ⟨c, hcm, hbc⟩ := List.any_eq_true.mp hbf
    refine boundFail_false hbc (fun x a hx ha => ?_) (cond_of_mem' hc hcm)
    rw [linN_eval (env := st.envAt r.k g s.data) h32 hmul x hx]
    show BitVec.ult _ (g 40) = true
    rw [h40]
    have h16 : 16 * r.prog.length < 2 ^ 64 := by omega
    have hlt : a * r.prog.length + 1 * pc < 16 * r.prog.length := by
      have := Nat.mul_le_mul_right r.prog.length (show a + 1 ≤ 16 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16,
      Nat.mod_eq_of_lt (lt_trans hlt h16), decide_eq_true_eq]
    exact hlt
  · -- past the last instruction: `valid0`
    have hend : r.prog.length = pc + 1 := by
      have := (cond_of_mem hc h2).symm.trans hlast
      simpa using this.symm
    simp only [stEdgeOk, Bool.and_eq_true] at h3
    obtain ⟨⟨hed, hcv⟩, hsto⟩ := h3
    obtain ⟨hrt', hws', -⟩ := store_leaf hr hS hA hm (edge_writes hed) hsto
    rw [h1] at hstop
    refine .done _ (.inr ⟨_, hA.next (B := valid0) hm hstop (σ := []) (p := 11) hed
      (fresh2_none (le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (st_cov hA hcv) ?_⟩)
    rw [← hend, List.take_length, stackedUpTo_all] at hws'
    exact ⟨fun op _ => encode_isSome op, hG, hrt', hws'⟩
  · -- the next instruction: `nx`
    have hnext : ¬r.prog.length = pc + 1 := by
      have := (cond_of_mem hc h2).symm.trans hlast
      simpa using this.symm
    have hpc1 : pc + 1 < r.prog.length := by omega
    simp only [stEdgeOk, Bool.and_eq_true] at h3
    obtain ⟨⟨hed, hcv⟩, hsto⟩ := h3
    obtain ⟨hrt', hws', hmine'⟩ := store_leaf hr hS hA hm (edge_writes hed) hsto
    rw [h1] at hstop
    set E := st.envAt r.k g s.data with hE
    have hgk : ∀ q, q ≠ 34 → q ≠ 35 → gOf σNx E q = g q := fun q h34' h35' => by
      show (sv σNx q).eval E = _
      rw [sv_of_none fun p hp => by
        simp only [σNx, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> simp <;> omega]
      rfl
    have hg35 : gOf σNx E 35 = g 35 + 48#64 := by
      show E.base 11 + BitVec.ofInt 64 48 = _
      rw [Env.base_eq (n := 48) (show (st.regions g)[11]? = some (g 35, 48) by
        rw [Cut.regions_get]; rfl)]
      rfl
    have hg34 : gOf σNx E 34 = BitVec.ofNat 64 (48 * (r.prog.length - (pc + 1))) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551568) (g 34) = _
      rw [h34, show r.prog.length - pc = r.prog.length - (pc + 1) + 1 by omega, dec48]
    have h17 : g 17 = rspOf r.m0 - BitVec.ofNat 64 fsz := base17 hA
    have h5 : g 5 = reg r.m0 .rdi := hA.fixed.regs .rdi
    have h23 : g 23 = addrOf gPowTablesLabel := base_ghost hA (r := 8) rfl (by rfl)
    have h33' : gOf σNx E 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8) := by
      rw [hgk 33 (by omega) (by omega)]; exact h33
    have h35' : gOf σNx E 35 = gOf σNx E 33 + BitVec.ofNat 64 (48 * (pc + 1)) := by
      rw [hg35, hgk 33 (by omega) (by omega), h35, BitVec.add_assoc,
        show 48 * (pc + 1) = 48 * pc + 48 by ring, BitVec.ofNat_add]
    have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem s'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hkeep : ∀ a, Mine r.σ0 S r.m0 a → ¬InRange (addrOf gPowTablesLabel) 56 a →
        s'.data.dmem.get? a = r.m0.dmem.get? a := fun a hmn ht =>
      (hmine' a hmn).trans (mine_kept hpre hS hA (by decide) hmn (by rw [h23]; exact ht))
    refine .done _ (.inl ⟨_, hA.next (B := nx) hm hstop (σ := σNx) (p := 11) hed
      (fresh_nx hr hS hpc1 hk0 (by rw [hgk 17 (by omega) (by omega)]; exact h17)
        (by rw [hgk 5 (by omega) (by omega)]; exact h5)
        (by rw [hgk 23 (by omega) (by omega)]; exact h23) h33' h35')
      (fun q hq => by cases hq) (fun q hq => ?_) (st_cov hA hcv) ?_⟩)
    · -- the next instruction's tag
      obtain rfl := List.mem_singleton.mp hq
      show (tagSym.eval _).toNat < 6
      rw [tag_of hr hpc1 (g := gOf σNx E) (Env.base_eq (n := 48)
        (show (nx.regions (gOf σNx E))[11]? = some (gOf σNx E 35, 48) by
          rw [Cut.regions_get]; rfl)) hkeep h33' h35']
      exact opTag_lt _
    · refine ⟨(hgk 32 (by omega) (by omega)).trans h32, _,
        core_succ hcore hpc1 (fun q _ _ h32' h34' h35' => ?_) ?_ ?_ ?_ ?_ ?_⟩
      · rw [Function.update_of_ne h32']
        exact hgk q h34' h35'
      · exact Function.update_self ..
      · rw [Function.update_of_ne (by decide)]; exact hg34
      · rw [Function.update_of_ne (by decide)]; exact hg35
      · exact hrt'
      · exact hws'

/-- **The dispatch** of instruction `pc + 1` through `.LJTI188_0`: to its arm. -/
theorem nx_step (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {s : MachineState} (hA : r.At S nx (Pnx rt r pc) g s) :
    Eventually (step1 Host.exe) (fun s' ↦ ∃ j', r.In S (arm j') (PArm rt r (pc + 1) j') s') s := by
  have hpre := hr.2
  obtain ⟨h32, j, hcore⟩ := hA.p
  have hcore' := hcore
  obtain ⟨hpc1, htag, -, -, h35, ⟨-, -, -, -, h33, -⟩, -, -⟩ := hcore'
  rw [Function.update_of_ne (by decide)] at h33
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)] at h35
  have hj : j < 6 := htag ▸ opTag_lt _
  obtain ⟨lv, hw, hall⟩ := nx_ok
  refine walk_leaves hr hA hw hall fun lf hlf s' ⟨hm, _, hstop⟩ => ?_
  simp only [nxLeafOk, Bool.and_eq_true, beq_iff_eq] at hlf
  obtain ⟨hst, hall6⟩ := hlf
  have h6 := List.all_eq_true.mp hall6 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at h6
  obtain ⟨hed, hcv⟩ := h6
  have h23 : g 23 = addrOf gPowTablesLabel := base_ghost hA (r := 8) rfl (by rfl)
  have hx : (tagSym.eval (nx.envAt r.k g s.data)).toNat = j := by
    rw [← htag]
    exact tag_of hr hpc1 (Env.base_eq (n := 48)
      (show (nx.regions g)[11]? = some (g 35, 48) by rw [Cut.regions_get]; rfl))
      (fun a hmn ht => mine_kept hpre hS hA (by decide) hmn (by rw [h23]; exact ht)) h33 h35
  rw [hst] at hstop
  have hpc' : s'.pc = Host.addrOf (r.k + (arm j).i) :=
    hstop.trans (arm_dispatch hr hS hA (by decide) rfl (by rfl) (by rfl) hj hx)
  refine .done _ ⟨j, _, hA.next (B := arm j) hm hpc' (σ := σInc) (p := 12) hed
    (fresh2_none (le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr) ?_⟩
  refine parm_iff.mpr (core_leaf hpre hS hA rfl hm (edge_writes hed) rfl hcore fun i h1 h2 => ?_)
  by_cases hi : i = 32
  · subst hi
    rw [Function.update_self]
    show BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1) = _
    rw [h32]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · rw [Function.update_of_ne hi]
    show (sv σInc i).eval _ = _
    rw [sv_of_none fun p hp => by
      simp only [σInc, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rw [hp]
      exact Ne.symm hi]
    rfl

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
