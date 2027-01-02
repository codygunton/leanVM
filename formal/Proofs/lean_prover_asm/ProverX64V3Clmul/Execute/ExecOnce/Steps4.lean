module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps3
import all ProverX64V3Clmul.Execute.ExecOnce.Walks2
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): the hint map's loop's buckets, pushes and the chunks' buffer (164, 194, 213)

- `bkt_step`: from `bkt` (entry `t`'s bucket, the event's slot): the event written, on to `put`;
  the bounds panic (`pc ≥ n`, 3377) is dead (`Entry2.pcLt`), and `grow_one` (`t = capacity`) too
  (`t < h`, the capacity);
- `put_step`: `at[pc] = t + 1` written; an entry left, back to `item` with the next slot; none,
  `malloc(56 ⌈h / 1024⌉)`'s return at `mr2`; the edge to `p231` with no chunk is dead (`h ≥ 1`);
- `mr2_step`: a block, on to `p231`; null, `handle_error`'s stop.

Values: `write_load_byte`, `write_var_byte` (a leaf's written bytes), `wordAt8`, `chunks_eval`,
`dec_eval`, `toNat_off`. The memory of `put`'s leaves: `put_leaf`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (fullPos bucketOf)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun.Worker (iter_ctz testBit_shr_shl blsrS)

public section

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat}

/-! ## Values -/

/-- **A byte a leaf copied from a load** of `n ≤ 8` bytes. -/
theorem write_load_byte {E : Env} {S : SState} {d' : MachineData} (hm : Match E S d') {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : E.regions[r]? = some (b, sz)) {o n : Nat} (hle : o + n ≤ sz)
    (hn : n ≤ 8) {r2 o2 : Nat}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (.load r2 o2 n, i)) {j : Nat} (hj : j < n)
    (hsome : (E.mem0.get? (E.base r2 + BitVec.ofNat 64 (o2 + j))).isSome) :
    d'.dmem.get? (b + BitVec.ofNat 64 (o + j)) = E.mem0.get? (E.base r2 + BitVec.ofNat 64 (o2 + j)) := by
  have h := hm.bytesAt_write hb hle hw j (by simp [hj])
  rw [addr_add] at h
  rw [h]
  simp only [List.getElem_map, List.getElem_range, Sym.eval]
  rw [byteOf_load hj hn]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  rw [hv]
  rfl

/-- **A byte a leaf wrote** of a value `v`. -/
theorem write_var_byte {E : Env} {S : SState} {d' : MachineData} (hm : Match E S d') {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : E.regions[r]? = some (b, sz)) {o n : Nat} (hle : o + n ≤ sz)
    {v : Sym} (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) {j : Nat} (hj : j < n) :
    d'.dmem.get? (b + BitVec.ofNat 64 (o + j)) = some (Sym.byteOf (v.eval E) j) := by
  have h := hm.bytesAt_write hb hle hw j (by simp [hj])
  rw [addr_add] at h
  rw [h]
  simp

omit [Host] in
/-- A word written byte by byte, `n` bytes of `x`'s value below `256 ^ n`. -/
theorem wordAt_bytes {d : DataMem} {a x : BitVec 64} {n : Nat} (hx : x.toNat < 256 ^ n)
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) : WordAt d a n x.toNat :=
  wordAt_of_digits hx fun i hi => by
    rw [h i hi]
    unfold Sym.byteOf
    rw [Nat.pow_mul]

/-- **The chunks** (`chunksS`): `⌈m / 1024⌉`. -/
theorem chunks_eval {E : Env} {m : Nat} (h45 : E.vars 45 = BitVec.ofNat 64 m) (hm : m < 2 ^ 32) :
    chunksS.eval E = BitVec.ofNat 64 ((m + 1023) / 1024) := by
  simp only [chunksS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [h45, show shiftCount .W64 (BitVec.ofNat 64 10) = 10 from rfl, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 (m + 1023)) >>> 10).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : m + 1023 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (m + 1023) / 1024 < 2 ^ 64)]

/-- **The items left, one fewer** (`decS`). -/
theorem dec_eval {E : Env} {m : Nat} (h44 : E.vars 44 = BitVec.ofNat 64 m) (hm1 : 1 ≤ m) :
    decS.eval E = BitVec.ofNat 64 (m - 1) := by
  simp only [decS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [h44]
  conv_lhs => rw [show m = (m - 1) + 1 by omega]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

omit [Host] in
/-- The address `x + i` within a range that does not wrap. -/
theorem toNat_off {x : BitVec 64} {i m : Nat} (hx : x.toNat + m ≤ 2 ^ 64) (hi : i < m) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i :=
  toNat_add_ofNat _ _ (by omega)

omit [Host] in
/-- `trunc32 (t + 1)` for `t + 1 < 2 ^ 32`. -/
theorem trunc32_toNat {m : Nat} (hm : m < 2 ^ 32) :
    (UnOp.apply .trunc .W32 (BitVec.ofNat 64 m)).toNat = m := by
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega)]

/-! ## The bucket's step -/

/-- **`bkt`'s step**: entry `t`'s event written, on to `put`; the bounds panic and `grow_one` dead. -/
theorem bkt_step (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc hs.length)
    (he2 : Entry2 c nc hs ctrl N) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c bkt (PBkt c nc hs ctrl N t G b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c put (PPut c nc hs ctrl N t G b) g' st')
      st := by
  obtain ⟨hL, hb16, htl, hmask, hbit, h38, h39⟩ := hA.p
  set E := bkt.envAt k g st.data
  obtain ⟨σ', bl, hrt, hT, hEv, hAt⟩ := hL.rt
  have hhl := he2.hLt
  obtain ⟨-, harea, hres, hvec, hkey, -⟩ := he2.bkt t htl
  set B0 := bucketOf ctrl ((fullPos c.m0.dmem ctrl N).getD t 0)
  have h38' : g 38 = B0 := h38
  have hreg10 : E.regions[10]? = some (g 38, 32) := rfl
  have hreg11 : E.regions[11]? = some (g 39, 32) := rfl
  have hbk : E.base 10 = B0 := by rw [Env.base_eq hreg10, h38']
  have hsame : ∀ i < 32, st.data.dmem.get? (B0 + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (B0 + BitVec.ofNat 64 i) := fun i hi =>
    area_same he (more := [(38, 32), (39, 32)]) rfl rfl hA harea hi
  have hload : ∀ o n, o + n ≤ 32 →
      E.load 10 o n = BitVec.ofNat 64 (wordOf c.m0.dmem (B0 + BitVec.ofNat 64 o) n) :=
    fun o n hon => by
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hbk]
      congr 1
      apply wordOf_congr
      intro i hi
      rw [addr_add]
      exact hsame _ (by omega)
  have hkeyv : E.load 10 0 4 = BitVec.ofNat 64 (keyAt hs t) := by
    rw [hload 0 4 (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hkey.2,
      key_of htl]
  have hkl : keyAt hs t < nc := by rw [key_of htl]; exact he2.pcLt _ (List.getElem_mem htl)
  have hnc : nc < 2 ^ 64 := by have := he1.codeLt; omega
  have hnc0 : nc ≠ 0 := by omega
  refine At2.walk hp hA wBkt ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- `pc ≥ n`: the bounds panic, dead
    exfalso
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.or_eq_true, beq_iff_eq] at h1
    rw [show E.vars 31 = BitVec.ofNat 64 nc from hL.g31, hkeyv] at h1
    rcases h1 with h1 | h1
    · simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc,
        Nat.mod_eq_of_lt (show keyAt hs t < 2 ^ 64 by omega)] at h1
      omega
    · have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc,
        Nat.mod_eq_of_lt (show keyAt hs t < 2 ^ 64 by omega)] at this
      omega
  · -- the event written, on to `put`
    have hpc' : st'.pc = Host.addrOf (k + put.i) := hpc
    have hW := edgeOk2_within ok_bkt
    have hkm : c.fr.Keeps st'.data := hA.kept.trans (hm.kept_ro hA.wf)
    rcases hT with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exact absurd h0 hnc0
    have hXE : (g 34, 32 * hs.length) ∈ (g 34, 32 * hs.length) :: [(g 32, 4 * nc)] :=
      List.mem_cons_self
    have hXT : (g 32, 4 * nc) ∈ (g 34, 32 * hs.length) :: [(g 32, 4 * nc)] :=
      List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have hnwE : (g 34).toNat + 32 * hs.length ≤ 2 ^ 64 := (hrt.handed _ hXE).2.1
    have hnwT : (g 32).toNat + 4 * nc ≤ 2 ^ 64 := (hrt.handed _ hXT).2.1
    have hap := hL.evTab hnc0
    unfold Apart at hap
    have h39n : (g 39).toNat = (g 34).toNat + 32 * t := by
      rw [h39]; exact toNat_off hnwE (by omega)
    obtain ⟨-, -, hsheap, hssafe⟩ := slot_heap hrt hXE (o := 32 * t) (n := 32)
      (by dsimp only; omega) (by decide)
    -- the leaf's writes
    have hout : ∀ a : BitVec 64, ¬((g 39).toNat ≤ a.toNat ∧ a.toNat < (g 39).toNat + 32) →
        ∀ q ∈ limW 11 32, q ≠ (0, 0, frameSize) → ∀ b' sz, E.regions[q.1]? = some (b', sz) →
          ¬(b'.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b'.toNat + q.2.2) :=
      fun a h q hq hq0 b' sz hb' hin => by
        rcases limW_cases hq with rfl | rfl
        · exact hq0 rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb'.symm.trans hreg11))
          exact h (by simpa using hin)
    have hrt1 : c.fr.RtNow σ' ((g 34, 32 * hs.length) :: [(g 32, 4 * nc)]) st'.data :=
      rtNow_leaf hA hrt hm hW (limW_safe he (more := [(38, 32), (39, 32)]) rfl hA hrt
        fun b' sz hb' => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb'.symm.trans hreg11))
          refine ⟨le_rfl, fun i hi => ?_⟩
          rw [h39]; exact hssafe i hi)
    have hagE : ∀ j < 32 * t, st'.data.dmem.get? (g 34 + BitVec.ofNat 64 j) =
        st.data.dmem.get? (g 34 + BitVec.ofNat 64 j) := fun j hj =>
      leaf_same he (more := [(38, 32), (39, 32)]) rfl hA hm hW (hrt.heapish hXE j (by omega))
        (hout _ fun hin => by rw [h39n, toNat_off hnwE (by omega)] at hin; omega)
    have hagT : ∀ j < 4 * nc, st'.data.dmem.get? (g 32 + BitVec.ofNat 64 j) =
        st.data.dmem.get? (g 32 + BitVec.ofNat 64 j) := fun j hj =>
      leaf_same he (more := [(38, 32), (39, 32)]) rfl hA hm hW (hrt.heapish hXT j hj)
        (hout _ fun hin => by rw [h39n, toNat_off hnwT hj] at hin; omega)
    -- slot `t`
    have hslotb : ∀ j < 16, st'.data.dmem.get? (g 34 + BitVec.ofNat 64 (32 * t + j)) =
        c.m0.dmem.get? (bucketAt c ctrl N t + BitVec.ofNat 64 (16 + j)) := fun j hj => by
      have hsome : ∀ o, o < 32 → (E.mem0.get? (E.base 10 + BitVec.ofNat 64 o)).isSome := fun o ho => by
        rw [hbk, show E.mem0 = st.data.dmem from rfl, hsame o ho]
        exact harea.1 o ho
      rcases Nat.lt_or_ge j 8 with hj8 | hj8
      · have h := write_load_byte hm hreg11 (o := 0) (n := 8) (by decide) (by decide) bkt_mem.1 hj8
          (hsome _ (by omega))
        rw [h39, addr_add, Nat.zero_add, hbk] at h
        rw [h]
        exact hsame _ (by omega)
      · obtain ⟨j', rfl⟩ : ∃ j', j = 8 + j' := ⟨j - 8, by omega⟩
        have h := write_load_byte hm hreg11 (o := 8) (n := 8) (by decide) (by decide) bkt_mem.2.1
          (j := j') (by omega) (hsome _ (by omega))
        rw [h39, addr_add, hbk] at h
        rw [h, show 16 + (8 + j') = 24 + j' by omega]
        exact hsame _ (by omega)
    have hslotk : WordAt st'.data.dmem (g 34 + BitVec.ofNat 64 (32 * t + 16)) 8
        ((hmFold nc hs t).2.2 % 2 ^ 64) := by
      have hw := wordAt_bytes (d := st'.data.dmem) (a := g 34 + BitVec.ofNat 64 (32 * t + 16))
        (x := g 43) (n := 8) (by have := (g 43).isLt; simpa using this) fun i hi => by
          have h := write_var_byte hm hreg11 (o := 16) (n := 8) (by decide) bkt_mem.2.2.1 hi
          rw [h39, addr_add] at h
          rw [addr_add, show 32 * t + 16 + i = 32 * t + (16 + i) by omega, h]; rfl
      rwa [hL.g43, BitVec.toNat_ofNat] at hw
    have hslotm : WordAt st'.data.dmem (g 34 + BitVec.ofNat 64 (32 * t + 24)) 4 (2 ^ 32 - 1) := by
      refine wordAt_of_digits (by norm_num) fun i hi => ?_
      have h := write_var_byte hm hreg11 (o := 24) (n := 4) (by decide) bkt_mem.2.2.2 hi
      rw [h39, addr_add] at h
      rw [addr_add, show 32 * t + 24 + i = 32 * t + (24 + i) by omega, h]
      simp only [Sym.eval, Sym.byteOf, BitVec.toNat_ofNat]
      rw [Nat.pow_mul]
      norm_num
    have hEv1 : EventsOk c nc hs ctrl N st'.data.dmem (g 34) (t + 1) :=
      EventsOk.snoc hEv hagE hslotb hslotk hslotm
    have hAt1 : AtOk st'.data.dmem (g 32) nc (hmFold nc hs t).1 := hAt.of_agree hagT
    -- the ghosts at `put`
    have h45 : gOf σBP E 45 = BitVec.ofNat 64 (t + 1) := by
      show (addc (.var 45) 1).eval E = _
      simp only [addc, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.vars 45 = BitVec.ofNat 64 t from hL.g45, ← BitVec.ofNat_add]
    have h46 : gOf σBP E 46 = g 32 + BitVec.ofNat 64 (4 * keyAt hs t) := by
      show (Sym.bin .add .W64 (.var 32) (.bin .mul .W64 (.load 10 0 4) (.lit 4))).eval E = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hkeyv, ← BitVec.ofNat_mul, show keyAt hs t * 4 = 4 * keyAt hs t from Nat.mul_comm _ _]
      rfl
    obtain ⟨hanw, hamap, haheap, -⟩ := slot_heap hrt1 hXT (o := 4 * keyAt hs t) (n := 4)
      (by dsimp only; omega) (by decide)
    have hal : put.aliases = [(bktS, 10, 32), (atS, 11, 0)] := rfl
    exact .done _ ⟨_, At2.next hA hm hpc' ok_bkt
      (fresh_mix he (B := put) (more := [(38, 32), (46, 4)]) rfl rfl (by decide)
        (fun j hj => by
          rcases hj with hj | rfl
          · exact List.mem_append_left _ hj
          · decide)
        rfl (by decide) (by show g 17 = _; exact hA.fixed.base_eq.trans rfl)
        (by show g Reg64.rdi.idx = _; exact hA.fixed.regs .rdi)
        (by show g Reg64.r9.idx = _; exact hA.fixed.regs .r9)
        (fun r hr b2 n2 hb2 => base_clean he (more := [(38, 32), (39, 32)]) rfl rfl hA hr
          ((regions_base (A := bkt) (B := put) (mA := [(38, 32), (39, 32)])
            (mB := [(38, 32), (46, 4)]) (g := g) (g' := gOf σBP E) rfl rfl (fun p hp => by
              simp only [baseRs, List.mem_cons, List.mem_nil_iff, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
            hr).symm.trans hb2))
        (fun b2 n2 hb2 => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (hb2.symm.trans (show (put.regions (gOf σBP E))[10]? = some (g 38, 32) from rfl)))
          rw [h38']
          exact ⟨harea, hres, hvec⟩)
        (fun b2 n2 hb2 => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (hb2.symm.trans (show (put.regions (gOf σBP E))[11]? = some (gOf σBP E 46, 4) from rfl)))
          rw [h46]
          exact ⟨hanw, hamap, haheap⟩)
        hkm)
      (fun q hq => by
        rw [hal] at hq
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact hA.m.aliases bktS 10 32 rfl
        · dsimp only
          rw [Env.base_eq (show (put.envAt k (gOf σBP E) st'.data).regions[11]? =
            some (gOf σBP E 46, 4) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          rfl)
      (fun q hq => by cases hq)
      (cov_heap (A := bkt) (B := put) (mA := [(38, 32), (39, 32)]) (mB := [(38, 32), (46, 4)])
        rfl rfl rfl rfl (by rfl) (r := 11) (n := 32) fun b' sz hb' a h1 h2 => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb'.symm.trans hreg11))
          obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
          rw [h39]; exact hsheap i hi)
      { toP1Base := ⟨hm.df.trans hL.df, hL.mf, hL.none, hL.g31, hL.g30, hL.g36⟩
        ne := hL.ne
        g33 := hL.g33
        tLt := htl
        bLt := hb16
        inN := hL.inN
        tEq := hL.tEq
        mask := hmask
        bit := hbit
        g41 := hL.g41
        g42 := hL.g42
        g43 := hL.g43
        g44 := hL.g44
        g45 := h45
        g35 := hL.g35
        g38 := h38
        g47 := hkeyv
        g46 := h46
        evTab := hL.evTab
        rt := ⟨σ', [(g 32, 4 * nc)], hrt1, .inr ⟨hnc0, rfl⟩, hEv1, hAt1⟩ }⟩
  · -- `t = capacity`: `grow_one`, dead
    exfalso
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at h1
    have h2 : BitVec.ofNat 64 t = BitVec.ofNat 64 hs.length := hL.g45.symm.trans (h1.trans hL.g35)
    have := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : hs.length < 2 ^ 64)] at this
    omega

/-! ## The push's step -/

/-- **`put`'s leaves' memory**: `at[pc] = t + 1` written, the events and the rest of the table
kept. -/
theorem put_leaf (he : Entry c) (he2 : Entry2 c nc hs ctrl N) {t G b : Nat} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : AtC k c put (PPut c nc hs ctrl N t G b) g st) {S : SState}
    (hm : Match (put.envAt k g st.data) S st1.data) (hW : writesWithin S (limW 11 4) = true)
    (hS : ∀ i < 4, findWrite 11 (0 + i) S.mem = some (.un .trunc .W32 (.var 45), i)) :
    nc ≠ 0 ∧ ∃ σ', c.fr.RtNow σ' ((g 34, 32 * hs.length) :: [(g 32, 4 * nc)]) st1.data ∧
      (∀ i < 4 * nc, c.fr.Heapish (g 32 + BitVec.ofNat 64 i)) ∧
      EventsOk c nc hs ctrl N st1.data.dmem (g 34) (t + 1) ∧
      AtOk st1.data.dmem (g 32) nc (hmFold nc hs (t + 1)).1 := by
  have hP : PPut c nc hs ctrl N t G b g st.data := hA.p
  set E := put.envAt k g st.data
  obtain ⟨σ', bl, hrt, hT, hEv, hAt⟩ := hP.rt
  have hhl := he2.hLt
  have htl := hP.tLt
  have hkl : keyAt hs t < nc := by rw [key_of htl]; exact he2.pcLt _ (List.getElem_mem htl)
  have hnc0 : nc ≠ 0 := by omega
  rcases hT with ⟨h0, -⟩ | ⟨-, rfl⟩
  · exact absurd h0 hnc0
  have hXE : (g 34, 32 * hs.length) ∈ (g 34, 32 * hs.length) :: [(g 32, 4 * nc)] :=
    List.mem_cons_self
  have hXT : (g 32, 4 * nc) ∈ (g 34, 32 * hs.length) :: [(g 32, 4 * nc)] :=
    List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hnwE : (g 34).toNat + 32 * hs.length ≤ 2 ^ 64 := (hrt.handed _ hXE).2.1
  have hnwT : (g 32).toNat + 4 * nc ≤ 2 ^ 64 := (hrt.handed _ hXT).2.1
  have hap := hP.evTab hnc0
  unfold Apart at hap
  have hreg11 : E.regions[11]? = some (g 46, 4) := rfl
  have h46n : (g 46).toNat = (g 32).toNat + 4 * keyAt hs t := by
    rw [hP.g46]; exact toNat_off hnwT (by omega)
  obtain ⟨-, -, -, hssafe⟩ := slot_heap hrt hXT (o := 4 * keyAt hs t) (n := 4)
    (by dsimp only; omega) (by decide)
  have hout : ∀ a : BitVec 64, ¬((g 46).toNat ≤ a.toNat ∧ a.toNat < (g 46).toNat + 4) →
      ∀ q ∈ limW 11 4, q ≠ (0, 0, frameSize) → ∀ b' sz, E.regions[q.1]? = some (b', sz) →
        ¬(b'.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b'.toNat + q.2.2) := fun a h q hq hq0 b' sz hb' hin => by
    rcases limW_cases hq with rfl | rfl
    · exact hq0 rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb'.symm.trans hreg11))
      exact h (by simpa using hin)
  refine ⟨hnc0, σ', rtNow_leaf hA hrt hm hW (limW_safe he (more := [(38, 32), (46, 4)]) rfl hA hrt
    fun b' sz hb' => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb'.symm.trans hreg11))
      refine ⟨le_rfl, fun i hi => ?_⟩
      rw [hP.g46]; exact hssafe i hi), fun i hi => hrt.heapish hXT i hi, ?_, ?_⟩
  · refine hEv.of_agree fun j hj => leaf_same he (more := [(38, 32), (46, 4)]) rfl hA hm hW
      (hrt.heapish hXE j (by have := hP.tLt; omega)) (hout _ fun hin => ?_)
    rw [h46n, toNat_off hnwE (by have := hP.tLt; omega)] at hin
    omega
  · -- the table: `at[pc] = t + 1`, the rest kept
    rw [hmFold_at_succ htl]
    intro pc hpc
    have hlenA : (hmFold nc hs t).1.length = nc := hmFold_atLen (Nat.le_of_lt htl)
    by_cases hpk : pc = hs[t].1
    · subst hpk
      have hv : ((hmFold nc hs t).1.set hs[t].1 (t + 1)).getD hs[t].1 0 = t + 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
        rfl
      rw [hv]
      have h45 : (UnOp.apply .trunc .W32 (g 45)).toNat = t + 1 := by
        rw [hP.g45]; exact trunc32_toNat (by omega)
      have hw := wordAt_bytes (d := st1.data.dmem) (a := g 32 + BitVec.ofNat 64 (4 * hs[t].1))
        (x := UnOp.apply .trunc .W32 (g 45)) (n := 4) (by rw [h45]; norm_num; omega)
        fun i hi => by
          have h := write_var_byte hm hreg11 (o := 0) (n := 4) (by decide) hS hi
          rw [hP.g46, key_of htl, Nat.zero_add] at h
          rw [h]; rfl
      rwa [h45] at hw
    · have hv : ((hmFold nc hs t).1.set hs[t].1 (t + 1)).getD pc 0 = (hmFold nc hs t).1.getD pc 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_set_ne (Ne.symm hpk)]
      rw [hv]
      refine (hAt pc hpc).of_agree fun j hj => ?_
      rw [addr_add]
      refine leaf_same he (more := [(38, 32), (46, 4)]) rfl hA hm hW
        (hrt.heapish hXT _ (by dsimp only; omega)) (hout _ fun hin => ?_)
      rw [h46n, toNat_off hnwT (by omega), key_of htl] at hin
      omega

/-- **`put`'s step**: an entry left, back to `item` with the slot taken; none,
`malloc(56 ⌈h / 1024⌉)`'s return at `mr2`. -/
theorem put_step (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hmal : MallocSpec c.rt c.S) {t G b : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c put (PPut c nc hs ctrl N t G b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', AtC k c item (PItem c nc hs ctrl N (t + 1) G (b + 1)) g' st') ∨
      ∃ g', AtC k c mr2 (PMr2 c nc hs ctrl N) g' st') st := by
  have hP : PPut c nc hs ctrl N t G b g st.data := hA.p
  obtain ⟨hk0, -, hk2⟩ := ok_put
  obtain ⟨hrsp, hrdi⟩ := mr2_call
  set E := put.envAt k g st.data
  have hhl := he2.hLt
  have htl := hP.tLt
  obtain ⟨-, harea, -, -, -, hlen⟩ := he2.bkt t htl
  set B0 := bucketOf ctrl ((fullPos c.m0.dmem ctrl N).getD t 0)
  have hbk : E.base 10 = B0 := by
    rw [Env.base_eq (show E.regions[10]? = some (g 38, 32) from rfl)]
    exact hP.g38
  have hlenv : E.load 10 24 8 = BitVec.ofNat 64 hs[t].2.length := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hbk, ← hlen.2]
    congr 1
    apply wordOf_congr
    intro i hi
    rw [addr_add]
    exact area_same he (more := [(38, 32), (46, 4)]) rfl rfl hA harea (by omega)
  have hkv : kS.eval E = BitVec.ofNat 64 (hmFold nc hs (t + 1)).2.2 := by
    simp only [kS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hlenv, show E.vars 43 = _ from hP.g43, ← BitVec.ofNat_add, hmFold_k_succ htl, Nat.add_comm]
  have hdec : decS.eval E = BitVec.ofNat 64 (hs.length - t - 1) :=
    dec_eval (show E.vars 44 = _ from hP.g44) (by omega)
  have hnzdec : (SBool.cmp .eq .W64 (.bin .and .W64 decS decS) (.lit 0)).eval E =
      decide (hs.length - t - 1 = 0) := nzE hdec (by omega)
  have hch : chunksS.eval E = BitVec.ofNat 64 ((t + 1 + 1023) / 1024) :=
    chunks_eval (show E.vars 45 = _ from hP.g45) (by omega)
  have hkl : keyAt hs t < nc := by rw [key_of htl]; exact he2.pcLt _ (List.getElem_mem htl)
  refine At2.walk hp hA wPut ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an entry left: back to `item`
    have h1 : hs.length - t - 1 ≠ 0 := by
      have h1 : (!((SBool.cmp .eq .W64 (.bin .and .W64 decS decS) (.lit 0)).eval E)) = true := hc.1
      rw [hnzdec] at h1
      simpa using h1
    have hpc' : st'.pc = Host.addrOf (k + item.i) := hpc
    have hW := edgeOk2_within hk0
    obtain ⟨hnc0, σ', hrt1, hheapT, hEv1, hAt1⟩ := put_leaf he he2 hA hm hW put_mem.1
    have hnz : (g 40).toNat % 2 ^ 16 ≠ 0 := by
      rw [hP.mask]
      intro h0
      have := testBit_shr_shl (grpBits c.m0.dmem ctrl G) b b
      rw [h0, Nat.zero_testBit] at this
      simp [hP.bit] at this
    obtain ⟨hb1, -, -, hnone1, hblsr⟩ := iter_ctz hP.mask hnz
    have hbb : ((g 40).setWidth 32).ctz.toNat = b := by
      by_contra hne
      have := hnone1 b le_rfl (by omega)
      rw [hP.bit] at this
      exact absurd this (by decide)
    rw [hbb] at hblsr
    obtain ⟨-, hcnt⟩ := iter_bkt (N := N) (d := c.m0.dmem) (ctrl := ctrl) hP.inN le_rfl hP.bLt
      hP.bit fun j' h1 h2 => absurd h2 (by omega)
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hk0 (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (cov_heap (A := put) (B := item) (mA := [(38, 32), (46, 4)]) (mB := []) rfl rfl rfl rfl
        (by rfl) (r := 11) (n := 4) fun b' sz hb' a h1 h2 => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (hb'.symm.trans (show E.regions[11]? = some (g 46, 4) from rfl)))
          obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
          rw [hP.g46, addr_add]
          exact hheapT _ (by omega))
      ⟨{ toP1Base := ⟨hm.df.trans hP.df, hP.mf, hP.none, hP.g31, hP.g30, hP.g36⟩
         ne := hP.ne
         g33 := hP.g33
         tLe := by omega
         j0Le := by have := hP.bLt; omega
         inN := hP.inN
         tEq := by rw [hcnt, ← hP.tEq]
         g41 := hP.g41
         g42 := hP.g42
         g43 := hkv
         g44 := by
           show decS.eval E = _
           rw [hdec, show hs.length - t - 1 = hs.length - (t + 1) by omega]
         g45 := hP.g45
         g35 := hP.g35
         evTab := hP.evTab
         rt := ⟨σ', [(g 32, 4 * nc)], hrt1, .inr ⟨hnc0, rfl⟩, hEv1, hAt1⟩ },
        by omega, hblsr⟩⟩)
  · -- no entry left and no chunk: dead (`h ≥ 1`)
    exfalso
    have h1 := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq] at h1
    rw [show Sym.eval (put.envAt k g st.data)
        (.bin .shr .W64 (.bin .add .W64 (.var 45) (.lit 1023)) (.lit 10)) =
        BitVec.ofNat 64 ((t + 1 + 1023) / 1024) from hch,
      show Sym.eval (put.envAt k g st.data) (.lit 0) = BitVec.ofNat 64 0 from rfl] at h1
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at this
    omega
  · -- `malloc(56 ⌈h / 1024⌉)`
    have hlast : t + 1 = hs.length := by
      have h1 : (!((SBool.cmp .eq .W64 (.bin .and .W64 decS decS) (.lit 0)).eval E)) = false :=
        hc.2.1
      rw [hnzdec] at h1
      have h0 : hs.length - t - 1 = 0 := by simpa using h1
      omega
    have hW := callOk2_within hk2
    obtain ⟨hnc0, σ', hrt1, -, hEv1, hAt1⟩ := put_leaf he he2 hA hm hW put_mem.2
    rw [hlast] at hEv1 hAt1
    have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hreg0 := region0 (B := put) (more := [(38, 32), (46, 4)]) rfl hA
    have hb0 : E.base 0 = c.fr.base := Env.base_eq hreg0
    have hrsp1 : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
    have hdf1 : st1.data.df = false := hm.df.trans hP.df
    have hc0 : (hs.length + 1023) / 1024 ≠ 0 := by omega
    have hdi : (reg st1.data .rdi).toNat = 56 * ((hs.length + 1023) / 1024) := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hm.regs .rdi _ hrdi]
      show (BinOp.apply .mul .W64 (chunksS.eval E) (BitVec.ofNat 64 56)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hch, hlast, ← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hXE : (g 34, 32 * hs.length) ∈ (g 34, 32 * hs.length) :: [(g 32, 4 * nc)] :=
      List.mem_cons_self
    have hXT : (g 32, 4 * nc) ∈ (g 34, 32 * hs.length) :: [(g 32, 4 * nc)] :=
      List.mem_cons_of_mem _ (List.mem_singleton_self _)
    refine (At2.call (B := mr2) (P' := PMr2 c nc hs ctrl N) (H' := heap c) hA hm hpc (hmal σ')
      ⟨hpre, by rw [hdi]; omega, (by call_rule hdf1)⟩ rfl (σ := σPM) (res := [(.rax, 48)]) (resM := [])
      (p := 10) (lim := limW 11 4) (clim := []) (cp := [])
      (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False) hk2 fun st2 hq => ?_).mono
      fun _ h => .inr ⟨_, h⟩
    obtain ⟨⟨σ'', hpost, hcase, hh⟩, hdf2⟩ := hq
    -- the function's blocks' bytes are kept by the call
    have hkeepB : ∀ X ∈ (g 34, 32 * hs.length) :: [(g 32, 4 * nc)], ∀ i < X.2,
        st2.data.dmem.get? (X.1 + BitVec.ofNat 64 i) = st1.data.dmem.get? (X.1 + BitVec.ofNat 64 i) :=
      fun X hX i hi => by
        refine hpost.2.2.2.1 _ ?_
        obtain ⟨hmap, -, hH⟩ := hrt1.handed X hX
        rintro (h | h | h | h)
        · exact (hH i hi).2.1 h
        · exact he.ok.not_scratchRet_of_heapish (hrt1.heapish hX i hi)
            (he.ok.scratch_sub hrsp1 (scratchRet_of_scratch' h))
        · exact h
        · have := hmap i hi
          rw [Option.isNone_iff_eq_none.mp h] at this
          exact absurd this (by decide)
    have hce := Fr.callEff_rt he.ok hrt1 hrsp1 hkm (G := fun _ ↦ False) (fun _ h => h.elim) hpost
      (E := E) (B := mr2) (g' := gC σPM [(.rax, 48)] [] E st2.data) (p := 10) (clim := [])
      (fun r b' n hr i hi => (hm.kept_ro hA.wf) _ (hA.wf.mapped r b' n hr i hi))
      (fun r b' n hr i hi => by
        by_cases h11 : r = 11
        · subst h11
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (hr.symm.trans (show E.regions[11]? = some (g 46, 4) from rfl)))
          rw [hP.g46, addr_add]
          have hiT : 4 * keyAt hs t + i < 4 * nc := by omega
          refine ⟨hrt1.at'.2.1.1 _ ((hrt1.live _).mpr (.inl hXT)) _ hiT, fun h => ?_, id⟩
          exact he.ok.not_scratchRet_of_heapish (hrt1.heapish hXT _ hiT)
            (he.ok.scratch_sub hrsp1 (scratchRet_of_scratch' h))
        · have hcl : c.fr.Clean b' n := by
            by_cases h10 : r = 10
            · subst h10
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
                (hr.symm.trans (show E.regions[10]? = some (g 38, 32) from rfl)))
              rw [hP.g38]; exact he.ok.clean_of_area harea
            · have hr12 : r < 12 := by
                by_contra hc12
                rw [show E.regions = put.regions g from rfl, Cut.regions_get,
                  List.getElem?_eq_none (by simp [put, baseRs]; omega)] at hr
                cases hr
              exact base_clean he (more := [(38, 32), (46, 4)]) rfl rfl hA (by omega) hr
          refine ⟨Fr.not_own_clean hrt1.own hcl hi, fun h => ?_, id⟩
          exact hcl.2.2 i hi (he.ok.scratch_out hrsp1 h))
    refine ⟨hce, (fun x hx => by cases hx), fresh2_none (B := mr2) (p := 10) (by decide),
      (fun q hq => by cases hq), (fun q hq => by cases hq), fun a ha => ?_, ?_⟩
    · rw [List.append_nil] at ha
      exact (cov_heap (A := put) (B := mr2) (mA := [(38, 32), (46, 4)]) (mB := []) rfl rfl rfl rfl
        (by rfl) (r := 11) (n := 4) (fun b' sz hb' a h1 h2 => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (hb'.symm.trans (show E.regions[11]? = some (g 46, 4) from rfl)))
          obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
          rw [hP.g46, addr_add]
          exact hrt1.heapish hXT _ (by omega)) a ha).elim .inl fun h => .inr (.inl h)
    · have h48 : gC σPM [(.rax, 48)] [] E st2.data 48 = reg st2.data .rax := rfl
      have hagE : ∀ j < 32 * hs.length, st2.data.dmem.get? (g 34 + BitVec.ofNat 64 j) =
          st1.data.dmem.get? (g 34 + BitVec.ofNat 64 j) := hkeepB _ hXE
      have hagT : ∀ j < 4 * nc, st2.data.dmem.get? (g 32 + BitVec.ofNat 64 j) =
          st1.data.dmem.get? (g 32 + BitVec.ofNat 64 j) := hkeepB _ hXT
      refine
        { toP1Base := ⟨hdf2, hP.mf, hP.none, hP.g31, hP.g30, hP.g36⟩
          g33 := hP.g33
          g43 := by show kS.eval E = _; rw [hkv, hlast]
          g45 := by show g 45 = _; rw [hP.g45, hlast]
          ev := hEv1.of_agree fun j hj => hagE j (by omega)
          at' := hAt1.of_agree hagT
          cap := .inr ⟨hP.ne, hP.g35⟩
          evTab := fun _ => hP.evTab
          ne := hP.ne
          g49 := by show chunksS.eval E = _; rw [hch, hlast]
          null := fun h0 => (hcase.resolve_right fun h => h.1 h0).2.2
          blk := fun hne => ?_ }
      rw [h48] at hne ⊢
      rcases hcase with ⟨h0, -⟩ | ⟨-, hH, -, hlive⟩
      · exact absurd h0 hne
      · rw [hdi] at hH hlive
        exact ⟨σ'', [(g 32, 4 * nc)], Fr.RtNow.alloc he.ok hrt1 hkm hpost hH hlive hh, .inr ⟨hnc0, rfl⟩,
          fun _ _ => apart_fresh (by omega) (by omega)
            (fun i hi => (hH.2.2 i hi).1.imp_right (·.resolve_right id))
            (fun i hi => ⟨hrt1.at'.2.1.1 _ ((hrt1.live _).mpr (.inl hXT)) i hi, (hrt1.handed _ hXT).1 i hi⟩)⟩

/-! ## The chunks' buffer -/

/-- **`mr2`'s step**: a block, on to `p231`; null, `handle_error`'s stop. -/
theorem mr2_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c mr2 (PMr2 c nc hs ctrl N) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c p231 (P231 c nc hs ctrl N) g' st') ∨
      AllocAbort st') st := by
  have hM : PMr2 c nc hs ctrl N g st.data := hA.p
  refine At2.walk hp hA wMr2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr (.of_raw hpc.1 (by rw [show reg st'.data .rdi = 8#64 from hm.regs .rdi (.lit 8) (by decide +kernel)]; decide)
        (hM.null (of_decide_eq_true (zE.symm.trans hc.1))))), fun st' ⟨hm, hc, hpc⟩ => ?_,
      trivial⟩
  have h48 : g 48 ≠ 0 := fun h0 => by
    have := zE.symm.trans hc.1
    exact absurd h0 (of_decide_eq_false this)
  obtain ⟨σ', bl, hrt, hT, hCT⟩ := hM.blk h48
  have hpc' : st'.pc = Host.addrOf (k + p231.i) := hpc
  have hW := edgeOk2_within ok_mr2
  have hne := hM.ne
  have hh0 : hs.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  have hc0 : (hs.length + 1023) / 1024 ≠ 0 := by omega
  have hsame : ∀ X ∈ (g 48, 56 * ((hs.length + 1023) / 1024)) :: (g 34, 32 * hs.length) :: bl,
      ∀ j < X.2, st'.data.dmem.get? (X.1 + BitVec.ofNat 64 j) =
        st.data.dmem.get? (X.1 + BitVec.ofNat 64 j) :=
    fun X hX j hj => leaf_same he (more := []) rfl hA hm hW (hrt.heapish hX j hj)
      fun q hq hq0 => absurd (List.mem_singleton.mp hq) hq0
  have hrt1 := rtNow_leaf hA hrt hm hW (frame_writes he (more := []) rfl hA hrt)
  exact .done _ (.inl ⟨_, At2.next hA hm hpc' ok_mr2 (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (frame_cov (A := mr2) (B := p231) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl))
    { toP1Base := ⟨hm.df.trans hM.df, hM.mf, hM.none, hM.g31, hM.g30, hM.g36⟩
      g33 := hM.g33
      g43 := hM.g43
      g45 := hM.g45
      ev := hM.ev.of_agree fun j hj =>
        hsame _ (List.mem_cons_of_mem _ List.mem_cons_self) j hj
      at' := by
        rcases hT with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact fun pc hpc => absurd hpc (Nat.not_lt_zero _)
        · exact hM.at'.of_agree fun j hj => hsame _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) j hj
      cap := hM.cap
      evTab := hM.evTab
      g49 := hM.g49
      chunks := .inr ⟨hc0, rfl⟩
      chTab := hCT
      rt := ⟨σ', bl, by simp only [chBlk, evBlk, hc0, hh0, ↓reduceIte]; exact hrt1, hT⟩ }⟩)

end

end ProverX64V3Clmul.Execute.ExecOnce
