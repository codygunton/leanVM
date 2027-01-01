module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps2
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the hint map's loop's head and groups (152, 157)

- `item_step`: from `item` after `t` entries at group `G`, slot `j0`: a slot left, its bucket at
  `bkt` (the mask's lowest bit `b`); none, the next group at `grp`;
- `grp_step`: from `grp` (group `G` done): the next group empty, `grp` at `G + 1`; else its lowest
  full slot's bucket at `bkt`.

The lemmas every step of the loop shares:
- values: `shl5_32` (`tzcnt << 5` on 32 bits), `bktS_eval`, `bkt_addr` (the bucket of the mask's
  lowest bit is `bucketOf ctrl (16 G + b)`), `next_base`, `evS_eval`, `end_32` (the bucket's alias),
  `shr_shl_eq` (a mask's bits below its lowest), `al16`;
- the heap's windows: `limW_cases`, `leaf_same` (a byte of the heap a leaf does not write),
  `limW_safe` (a leaf's writes to the frame and to a window of a live block are safe), `cov_heap`
  (and covered), `slot_heap` (a window of a block of the function's), `base_clean`,
  `regions_base` and `fresh_mix` (the new windows of `bkt` and `put`: the bucket, read-only, an
  area; the event's or the table's slot, born, of a block);
- the facts: `EventsOk.of_agree`, `AtOk.of_agree`, `loop_leaf0` (`LoopAt`'s memory after a leaf
  that writes only the frame).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (fullPos bucketOf)
open ProverX64V3Clmul.Execute.SegRun.Worker (cond_ne16 cond_merge16 iter_ctz ctz32_apply
  testBit_shr_shl notGrpS mergeGrpS blsrS)

public section

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat}

/-! ## Values -/

omit [Host] in
/-- `b << 5` on 32 bits, `b < 16`. -/
theorem shl5_32 {b : Nat} (hb : b < 16) :
    BinOp.apply .shl .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, shiftCount, shiftMask]
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- **The bucket plus 32** (`bktS`): R13 less `32 b`, `b` the mask's `tzcnt`. -/
theorem bktS_eval {E : Env} {b : Nat} (hb : b < 16)
    (hctz : UnOp.apply .ctz .W32 (E.vars 40) = BitVec.ofNat 64 b) :
    bktS.eval E = E.vars 41 - BitVec.ofNat 64 (32 * b) := by
  simp only [bktS, Sym.eval]
  rw [hctz, shl5_32 hb]
  simp only [BinOp.apply, low_W64, ext_W64]

omit [Host] in
/-- **The bucket of slot `b` of group `G`**: `ctrl - 512 G - 32 b - 32`. -/
theorem bkt_addr (ctrl : BitVec 64) (G b : Nat) :
    ctrl - BitVec.ofNat 64 (512 * G) - BitVec.ofNat 64 (32 * b) +
      BitVec.ofNat 64 18446744073709551584 = bucketOf ctrl (16 * G + b) := by
  rw [bucketOf, show BitVec.ofNat 64 18446744073709551584 = -(32#64) by decide,
    ← BitVec.sub_eq_add_neg, BitVec.sub_sub, BitVec.sub_sub, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, show 512 * G + (32 * b + 32) = 32 * (16 * G + b + 1) by ring]

omit [Host] in
/-- **The next group's data base**: `ctrl - 512 G - 512`. -/
theorem next_base (ctrl : BitVec 64) (G : Nat) :
    ctrl - BitVec.ofNat 64 (512 * G) + BitVec.ofNat 64 18446744073709551104 =
      ctrl - BitVec.ofNat 64 (512 * (G + 1)) := by
  rw [show BitVec.ofNat 64 18446744073709551104 = -(512#64) by decide,
    ← BitVec.sub_eq_add_neg, BitVec.sub_sub, ← BitVec.ofNat_add,
    show 512 * G + 512 = 512 * (G + 1) by ring]

omit [Host] in
/-- The bucket's alias: `x - 32 + 32`. -/
theorem end_32 (x : BitVec 64) :
    x = x + BitVec.ofNat 64 18446744073709551584 + BitVec.ofInt 64 32 := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 18446744073709551584 + BitVec.ofInt 64 32 = 0#64 by
    decide, BitVec.add_zero]

/-- **The event's slot** (`evS`): the buffer plus `32 t`. -/
theorem evS_eval {E : Env} {t : Nat} (h45 : E.vars 45 = BitVec.ofNat 64 t) (ht : 32 * t < 2 ^ 64) :
    evS.eval E = E.vars 34 + BitVec.ofNat 64 (32 * t) := by
  simp only [evS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl, h45]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : t < 2 ^ 64), Nat.mod_eq_of_lt (by show t * 32 < 2 ^ 64; omega)]
  show t * 32 = 32 * t % 2 ^ 64
  rw [Nat.mod_eq_of_lt ht]
  exact Nat.mul_comm t 32

omit [Host] in
/-- A mask's bits from `j0` are its bits from `b` when none is set in `[j0, b)`. -/
theorem shr_shl_eq {F j0 b : Nat} (hjb : j0 ≤ b)
    (hnone : ∀ j', j0 ≤ j' → j' < b → F.testBit j' = false) :
    F >>> j0 <<< j0 = F >>> b <<< b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_shr_shl, testBit_shr_shl]
  by_cases h1 : b ≤ i
  · simp [h1, show j0 ≤ i by omega]
  · by_cases h2 : j0 ≤ i
    · simp [h1, h2, hnone i h2 (by omega)]
    · simp [h1, h2]

omit [Host] in
/-- A 16-aligned base plus a multiple of 16 is 16-aligned. -/
theorem al16 {x : BitVec 64} (hx : x.toNat % 16 = 0) (m : Nat) :
    (x + BitVec.ofNat 64 (16 * m)).toNat % 16 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  omega

omit [Host] in
/-- `t` below `2 ^ 32` from `t ≤ h`, `h` the map's entries. -/
theorem key_of {hs : List (Nat × List RHint)} {t : Nat} (ht : t < hs.length) :
    keyAt hs t = hs[t].1 := by
  simp [keyAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

/-! ## The heap's windows -/

omit [Host] in
theorem limW_cases {r n : Nat} {q : Nat × Nat × Nat} (hq : q ∈ limW r n) :
    q = (0, 0, frameSize) ∨ q = (r, 0, n) := by
  simpa [limW] using hq

/-- **A heap byte a leaf leaves alone**: the leaf's writes in `lim`, the frame or ranges apart from
the byte. -/
theorem leaf_same (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtC k c B P g st) {S : SState} (hm : Match (B.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hW : writesWithin S lim = true) {a : BitVec 64}
    (ha : c.fr.Heapish a)
    (hout : ∀ q ∈ lim, q ≠ (0, 0, frameSize) → ∀ b sz,
      (B.envAt k g st.data).regions[q.1]? = some (b, sz) →
      ¬(b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2)) :
    st1.data.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hW a ?_
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  by_cases hq0 : q = (0, 0, frameSize)
  · subst hq0
    rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq,
      show g 17 = c.fr.base from hA.fixed.base_eq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    obtain ⟨j, hj, he'⟩ := addr_of_range (b := c.fr.base) (a := a) (n := frameSize + 8)
      (by omega) (by omega)
    exact Fr.heapish_not_clean ha he.ok.frame_clean hj he'
  · exact hout q hq hq0 b sz hb ⟨h1, h2⟩

/-- **A leaf's writes are safe**: the frame's, and region `r`'s first `n` bytes, safe. -/
theorem limW_safe (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c B P g st) {σ' : RtState} {bl : List Region} {d : MachineData}
    (hrt : c.fr.RtNow σ' bl d) {r n : Nat}
    (hr : ∀ b sz, (B.envAt k g st.data).regions[r]? = some (b, sz) →
      n ≤ sz ∧ ∀ i < sz, ByteSafe σ' (b + BitVec.ofNat 64 i)) :
    ∀ q ∈ limW r n, ∀ b sz, (B.envAt k g st.data).regions[q.1]? = some (b, sz) →
      q.2.2 ≤ sz ∧ ∀ i < sz, ByteSafe σ' (b + BitVec.ofNat 64 i) := fun q hq b sz hb => by
  rcases limW_cases hq with rfl | rfl
  · exact frame_writes he hrs hA hrt _ (List.mem_singleton_self _) b sz hb
  · exact hr b sz hb

/-- **A leaf's writes are covered**: the frame's by the frame, region `r`'s first `n` bytes by the
heap. -/
theorem cov_heap {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = baseRs ++ mA)
    (hrsB : B.rs = baseRs ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0)
    {g g' : Nat → BitVec 64} (h17 : g' 17 = g 17) {d d' : MachineData} {r n : Nat}
    (hheap : ∀ b sz, (A.envAt k g d).regions[r]? = some (b, sz) → ∀ a : BitVec 64,
      b.toNat ≤ a.toNat → a.toNat < b.toNat + n → c.fr.Heapish a) (a : BitVec 64)
    (h : InLim (A.envAt k g d) (A.dirty ++ limW r n) a ∨ heap c g a) :
    InLim (B.envAt k g' d') B.dirty a ∨ heap c g' a := by
  have hfr : InLim (A.envAt k g d) (A.dirty ++ lim0) a → InLim (B.envAt k g' d') B.dirty a ∨
      heap c g' a := fun h =>
    frame_cov (k := k) (c := c) hrsA hrsB hdA hdB h17 a (.inl h)
  rcases h with h | h
  · rw [inLim_append] at h
    rcases h with h | ⟨q, hq, b, sz, hb, h1, h2⟩
    · exact hfr (inLim_append.mpr (.inl h))
    · rcases limW_cases hq with rfl | rfl
      · exact hfr (inLim_append.mpr (.inr ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩))
      · exact .inr (hheap b sz hb a (by simpa using h1) h2)
  · exact .inr h

/-- **A window of a block of the function's**: `n` bytes from offset `o`, data memory, not
wrapping, heapish, safe. -/
theorem slot_heap {σ' : RtState} {bl : List Region} {d : MachineData} (hrt : c.fr.RtNow σ' bl d)
    {X : Region} (hX : X ∈ bl) {o n : Nat} (hon : o + n ≤ X.2) (hn : 0 < n) :
    NoWrap (X.1 + BitVec.ofNat 64 o) n ∧ Mapped d.dmem (X.1 + BitVec.ofNat 64 o) n ∧
      (∀ i < n, c.fr.Heapish (X.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      ∀ i < n, ByteSafe σ' (X.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hnw, -⟩ := hrt.handed X hX
  unfold NoWrap at hnw
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [addr_add]; exact hmap _ (by omega)
  · rw [addr_add]; exact hrt.heapish hX _ (by omega)
  · rw [addr_add]; exact hrt.safe hX (by omega)

/-- **The base regions are clean** at a cut whose regions start with `baseRs`. -/
theorem base_clean (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) (hl : B.labels = baseLabels)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c B P g st) {r : Nat} (hr10 : r < 10) {b : BitVec 64} {n : Nat}
    (hr : (B.envAt k g st.data).regions[r]? = some (b, n)) : c.fr.Clean b n := by
  have hb := Env.base_eq hr
  have hgot : ∀ (l : Label) (j : Nat), baseLabels.lookup (gotLabel l) = some j →
      (B.envAt k g st.data).base j = gotAddr l :=
    fun l j h => hA.m.labels _ _ (by show B.labels.lookup _ = _; rw [hl]; exact h)
  have hreg : (B.envAt k g st.data).regions[r]? = (baseRs.map fun p => (g p.1, p.2))[r]? := by
    show (B.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega),
      List.getElem?_map]
  rw [hreg] at hr
  simp only [baseRs, List.map_cons, List.map_nil] at hr
  have hfx := hA.fixed
  match r, hr, hb with
  | 0, hr, _ =>
    cases hr; rw [show g 17 = c.fr.base from hfx.base_eq.trans rfl]; exact he.ok.frame_clean
  | 1, hr, hb => cases hr; rw [hfx.regs .rdi]; exact he.ok.clean_of_area he.res
  | 2, hr, hb => cases hr; rw [hfx.regs .rsi]; exact he.ok.clean_of_area he.prog
  | 3, hr, hb => cases hr; rw [hfx.regs .r8]; exact he.ok.clean_of_area he.pub
  | 4, hr, hb => cases hr; rw [hfx.regs .r9]; exact he.ok.clean_of_area he.vec
  | 5, hr, hb => cases hr; rw [← hb, hgot "malloc" 5 (by decide)]; exact he.ok.got_clean (by decide)
  | 6, hr, hb => cases hr; rw [← hb, hgot "calloc" 6 (by decide)]; exact he.ok.got_clean (by decide)
  | 7, hr, hb => cases hr; rw [← hb, hgot "free" 7 (by decide)]; exact he.ok.got_clean (by decide)
  | 8, hr, hb => cases hr; rw [← hb, hgot "memcpy" 8 (by decide)]; exact he.ok.got_clean (by decide)
  | 9, hr, hb => cases hr; rw [← hb, hgot "bcmp" 9 (by decide)]; exact he.ok.got_clean (by decide)
  | _ + 10, hr, _ => simp at hr

omit [Host] in
/-- **The base regions of an edge's target are its source's** when the edge keeps their ghosts. -/
theorem regions_base {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = baseRs ++ mA)
    (hrsB : B.rs = baseRs ++ mB) {g g' : Nat → BitVec 64} (hg : ∀ p ∈ baseRs, g' p.1 = g p.1)
    {r : Nat} (hr : r < 10) : (B.regions g')[r]? = (A.regions g)[r]? := by
  have hlen : r < baseRs.length := by simp [baseRs]; omega
  rw [Cut.regions_get, Cut.regions_get, hrsA, hrsB, List.getElem?_append_left hlen,
    List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen]
  simp only [Option.map_some, hg _ (List.getElem_mem hlen)]

/-- **The windows of `bkt` and `put`**: region 10 the bucket (read-only, an area apart from the
result and the `Vec`), region 11 a window of a block of the function's (born), the first `p` (10
or 11) inherited. -/
theorem fresh_mix (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlen : B.rs.length = 12) (hpos : ∀ q ∈ B.rs, 0 < q.2)
    (hro : ∀ j, j ∈ baseRo ∨ j = 10 → j ∈ B.ro) (hborn : B.born = [11])
    {g' : Nat → BitVec 64} {p : Nat} (hp : 10 ≤ p) (h17 : g' 17 = c.fr.base)
    (hrdi : g' Reg64.rdi.idx = c.res) (hr9 : g' Reg64.r9.idx = c.vec)
    (hcl : ∀ r < 10, ∀ b n, (B.regions g')[r]? = some (b, n) → c.fr.Clean b n)
    (h10 : ∀ b n, (B.regions g')[10]? = some (b, n) →
      c.fr.Area b n ∧ Apart b n c.res 296 ∧ Apart b n c.vec 24)
    {d : MachineData}
    (h11w : ∀ b n, (B.regions g')[11]? = some (b, n) → NoWrap b n ∧ Mapped d.dmem b n ∧
      ∀ i < n, c.fr.Heapish (b + BitVec.ofNat 64 i))
    (hk : c.fr.Keeps d) : Fresh2 c.m0 d c.fr.Out B g' p := by
  have hlt : ∀ r b n, (B.regions g')[r]? = some (b, n) → r < 12 ∧ 0 < n := fun r b n h => by
    rw [Cut.regions_get] at h
    cases hq : B.rs[r]? with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hrl : r < B.rs.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hq
        cases hq
      exact ⟨by omega, hpos q (List.mem_of_getElem? hq)⟩
  have hbase : ∀ r2 b2 n2, r2 < 10 → (B.regions g')[r2]? = some (b2, n2) →
      (baseRs.map fun p => (g' p.1, p.2))[r2]? = some (b2, n2) := fun r2 b2 n2 hr2 h => by
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)] at h
    rw [List.getElem?_map]; exact h
  intro r hr b n hb
  obtain ⟨hr12, hn⟩ := hlt r b n hb
  rcases (by omega : r = 10 ∨ r = 11) with rfl | rfl
  · -- the bucket
    obtain ⟨harea, hres, hvec⟩ := h10 b n hb
    have hcl0 := he.ok.clean_of_area harea
    refine ⟨(hcl0.mapped hk), hcl0.1, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ => hcl0.2.2,
      fun h => by simp [hborn] at h⟩
    have hr2 : r2 ∉ B.ro := hro2.resolve_left fun h => h (hro 10 (.inr rfl))
    obtain ⟨hr212, hn2⟩ := hlt r2 b2 n2 hb2
    by_cases h2 : r2 = 11
    · subst h2
      obtain ⟨-, -, hheap⟩ := h11w b2 n2 hb2
      exact Apart.symm' (Fr.apart_of_heapish hn2 hn hheap hcl0)
    have hlt10 : r2 < 10 := by omega
    have hb2' := hbase r2 b2 n2 hlt10 hb2
    have nro : ∀ j ∈ baseRo, r2 ≠ j := fun j hj h => hr2 (h ▸ hro j (.inl hj))
    match r2, hlt10, hb2' with
    | 0, _, hb2 =>
      simp only [baseRs, List.map_cons, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h17]; exact Apart.symm' (he.ok.area_frame harea)
    | 1, _, hb2 =>
      simp only [baseRs, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [hrdi]; exact hres
    | 4, _, hb2 =>
      simp only [baseRs, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [hr9]; exact hvec
    | 2, _, _ => exact absurd rfl (nro 2 (by decide))
    | 3, _, _ => exact absurd rfl (nro 3 (by decide))
    | 5, _, _ => exact absurd rfl (nro 5 (by decide))
    | 6, _, _ => exact absurd rfl (nro 6 (by decide))
    | 7, _, _ => exact absurd rfl (nro 7 (by decide))
    | 8, _, _ => exact absurd rfl (nro 8 (by decide))
    | 9, _, _ => exact absurd rfl (nro 9 (by decide))
  · -- the slot
    obtain ⟨hnw, hmap, hheap⟩ := h11w b n hb
    refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by simp [hborn]) h,
      fun _ i hi => ?_⟩
    · obtain ⟨hr212, hn2⟩ := hlt r2 b2 n2 hb2
      have hc2 : c.fr.Clean b2 n2 := by
        by_cases h10' : r2 = 10
        · subst h10'; exact he.ok.clean_of_area (h10 b2 n2 hb2).1
        · exact hcl r2 (by omega) b2 n2 hb2
      exact Fr.apart_of_heapish hn hn2 hheap hc2
    · rcases hheap i hi with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-! ## The loop's memory -/

omit [Host] in
/-- **The events' slots after a change** that keeps their bytes. -/
theorem EventsOk.of_agree {d d' : DataMem} {buf : BitVec 64} {t : Nat}
    (h : EventsOk c nc hs ctrl N d buf t)
    (hag : ∀ j < 32 * t, d'.get? (buf + BitVec.ofNat 64 j) = d.get? (buf + BitVec.ofNat 64 j)) :
    EventsOk c nc hs ctrl N d' buf t := fun i hi => by
  obtain ⟨h1, h2, h3⟩ := h i hi
  refine ⟨fun j hj => (hag _ (by omega)).trans (h1 j hj), h2.of_agree fun j hj => ?_,
    h3.of_agree fun j hj => ?_⟩
  · rw [addr_add]; exact hag _ (by omega)
  · rw [addr_add]; exact hag _ (by omega)

omit [Host] in
/-- **One more event**: the old slots kept, slot `t` the bucket's words, `k`, `NO_MARK`. -/
theorem EventsOk.snoc {d d' : DataMem} {buf : BitVec 64} {t : Nat}
    (h : EventsOk c nc hs ctrl N d buf t)
    (hag : ∀ j < 32 * t, d'.get? (buf + BitVec.ofNat 64 j) = d.get? (buf + BitVec.ofNat 64 j))
    (hb : ∀ j < 16, d'.get? (buf + BitVec.ofNat 64 (32 * t + j)) =
      c.m0.dmem.get? (bucketAt c ctrl N t + BitVec.ofNat 64 (16 + j)))
    (hk : WordAt d' (buf + BitVec.ofNat 64 (32 * t + 16)) 8 ((hmFold nc hs t).2.2 % 2 ^ 64))
    (hmk : WordAt d' (buf + BitVec.ofNat 64 (32 * t + 24)) 4 (2 ^ 32 - 1)) :
    EventsOk c nc hs ctrl N d' buf (t + 1) := fun i hi => by
  rcases Nat.lt_or_ge i t with hit | hit
  · exact EventsOk.of_agree h hag i hit
  · obtain rfl : i = t := by omega
    exact ⟨hb, hk, hmk⟩

omit [Host] in
/-- **The table after a change** that keeps its bytes. -/
theorem AtOk.of_agree {d d' : DataMem} {tab : BitVec 64} {at' : List Nat}
    (h : AtOk d tab nc at')
    (hag : ∀ j < 4 * nc, d'.get? (tab + BitVec.ofNat 64 j) = d.get? (tab + BitVec.ofNat 64 j)) :
    AtOk d' tab nc at' := fun pc hpc =>
  (h pc hpc).of_agree fun j hj => by rw [addr_add]; exact hag _ (by omega)

/-- **The loop's memory after a leaf** that writes only the frame: the runtime, the events' first
`t` slots, the table. -/
theorem loop_leaf0 (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtC k c B P g st) {S : SState} (hm : Match (B.envAt k g st.data) S st1.data)
    (hW : writesWithin S lim0 = true) {σ' : RtState} {bl : List Region} {t : Nat}
    (hrt : c.fr.RtNow σ' ((g 34, 32 * hs.length) :: bl) st.data) (hT : TabBlk nc g bl)
    (htl : t ≤ hs.length) (hEv : EventsOk c nc hs ctrl N st.data.dmem (g 34) t) {at' : List Nat}
    (hAt : AtOk st.data.dmem (g 32) nc at') :
    c.fr.RtNow σ' ((g 34, 32 * hs.length) :: bl) st1.data ∧
      EventsOk c nc hs ctrl N st1.data.dmem (g 34) t ∧ AtOk st1.data.dmem (g 32) nc at' := by
  have hsame : ∀ X ∈ (g 34, 32 * hs.length) :: bl, ∀ j < X.2,
      st1.data.dmem.get? (X.1 + BitVec.ofNat 64 j) = st.data.dmem.get? (X.1 + BitVec.ofNat 64 j) :=
    fun X hX j hj => leaf_same he hrs hA hm hW (hrt.heapish hX j hj)
      fun q hq hq0 => absurd (List.mem_singleton.mp hq) hq0
  refine ⟨rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt),
    hEv.of_agree fun j hj => hsame _ List.mem_cons_self j (by dsimp only; omega), ?_⟩
  rcases hT with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact fun pc hpc => absurd hpc (Nat.not_lt_zero _)
  · exact hAt.of_agree fun j hj =>
      hsame _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) j hj

/-! ## The steps -/

/-- The group `G`'s control bytes, region 10 at a cut, are the entry's. -/
theorem grp_bytes (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hne : hs ≠ []) {B : Cut2}
    {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hd : B.dirty = lim0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c B P g st) {G : Nat} (hG : 16 * G + 16 ≤ N)
    (h10 : (B.envAt k g st.data).regions[10]? = some (ctrl + BitVec.ofNat 64 (16 * G), 16)) :
    ∀ j < 16, (B.envAt k g st.data).mem0.get? ((B.envAt k g st.data).base 10 + BitVec.ofNat 64 j) =
      c.m0.dmem.get? (ctrl + BitVec.ofNat 64 (16 * G + j)) := fun j hj => by
  rw [Env.base_eq h10, ← addr_add]
  exact area_same he hrs hd hA (he2.grp hne G hG).1 hj

/-- **`item`'s step**: a slot left, its bucket and the event's slot at `bkt`; none, `grp`. -/
theorem item_step (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) {t G j0 : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c item (PItem c nc hs ctrl N t G j0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ b g', AtC k c bkt (PBkt c nc hs ctrl N t G b) g' st') ∨
      ∃ g', AtC k c grp (PGrp c nc hs ctrl N t G) g' st') st := by
  obtain ⟨hL, htl, hmask⟩ := hA.p
  obtain ⟨hk0, hk1⟩ := ok_item
  set E := item.envAt k g st.data
  obtain ⟨σ', bl, hrt, hT, hEv, hAt⟩ := hL.rt
  have hhl := he2.hLt
  refine At2.walk hp hA wItem ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- a slot left: its bucket
    have hnz := (cond_ne16 hc.1).mpr rfl
    change (g 40).toNat % 2 ^ 16 ≠ 0 at hnz
    obtain ⟨hb0, hb16, hbit, hnone, -⟩ := iter_ctz hmask hnz
    generalize hbd : ((g 40).setWidth 32).ctz.toNat = b at hb0 hb16 hbit hnone
    have hctz : UnOp.apply .ctz .W32 (g 40) = BitVec.ofNat 64 b := by rw [ctz32_apply, hbd]
    have hpc' : st'.pc = Host.addrOf (k + bkt.i) := hpc
    have hW := edgeOk2_within hk0
    obtain ⟨hget, -⟩ := iter_bkt (N := N) (d := c.m0.dmem) (ctrl := ctrl) hL.inN hb0 hb16 hbit hnone
    rw [← hL.tEq] at hget
    have hpos : (fullPos c.m0.dmem ctrl N).getD t 0 = 16 * G + b := by
      simp [List.getD_eq_getElem?_getD, hget]
    have hbS : bktS.eval E = g 41 - BitVec.ofNat 64 (32 * b) := bktS_eval hb16 hctz
    have h38 : gOf σIB E 38 = bucketAt c ctrl N t := by
      show (addc bktS 18446744073709551584).eval E = _
      simp only [addc, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hbS, hL.g41, bkt_addr, bucketAt, hpos]
    have h39 : gOf σIB E 39 = g 34 + BitVec.ofNat 64 (32 * t) :=
      evS_eval (E := E) hL.g45 (by omega)
    obtain ⟨-, harea, hres, hvec, -, -⟩ := he2.bkt t htl
    have hX : (g 34, 32 * hs.length) ∈ (g 34, 32 * hs.length) :: bl := List.mem_cons_self
    obtain ⟨hrt1, hEv1, hAt1⟩ := loop_leaf0 he (more := []) rfl hA hm hW hrt hT hL.tLe hEv hAt
    obtain ⟨hsnw, hsmap, hsheap, -⟩ := slot_heap hrt1 hX (o := 32 * t) (n := 32)
      (by dsimp only; omega) (by decide)
    have hkm : c.fr.Keeps st'.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hal : bkt.aliases = [(bktS, 10, 32), (evS, 11, 0)] := rfl
    refine .done _ (.inl ⟨b, _, At2.next hA hm hpc' hk0
      (fresh_mix he (B := bkt) (more := [(38, 32), (39, 32)]) rfl rfl (by decide)
        (fun j hj => by
          rcases hj with hj | rfl
          · exact List.mem_append_left _ hj
          · decide)
        rfl le_rfl (by show g 17 = _; exact hA.fixed.base_eq.trans rfl)
        (by show g Reg64.rdi.idx = _; exact hA.fixed.regs .rdi)
        (by show g Reg64.r9.idx = _; exact hA.fixed.regs .r9)
        (fun r hr b2 n2 hb2 => base_clean he (more := []) rfl rfl hA hr
          ((regions_base (A := item) (B := bkt) (mA := []) (mB := [(38, 32), (39, 32)])
            (g := g) (g' := gOf σIB E) rfl rfl (fun p hp => by
              simp only [baseRs, List.mem_cons, List.mem_nil_iff, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
            hr).symm.trans hb2))
        (fun b2 n2 hb2 => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (hb2.symm.trans (show (bkt.regions (gOf σIB E))[10]? = some (gOf σIB E 38, 32) from rfl)))
          rw [h38]
          exact ⟨harea, hres, hvec⟩)
        (fun b2 n2 hb2 => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (hb2.symm.trans (show (bkt.regions (gOf σIB E))[11]? = some (gOf σIB E 39, 32) from rfl)))
          rw [h39]
          exact ⟨hsnw, hsmap, hsheap⟩)
        hkm)
      (fun q hq => by
        rw [hal] at hq
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · dsimp only
          rw [Env.base_eq (show (bkt.envAt k (gOf σIB E) st'.data).regions[10]? =
            some (gOf σIB E 38, 32) from rfl)]
          show bktS.eval (bkt.envAt k (gOf σIB E) st'.data) =
            (addc bktS 18446744073709551584).eval E + BitVec.ofInt 64 32
          simp only [addc, Sym.eval, BinOp.apply, low_W64, ext_W64]
          rw [← end_32, bktS_eval (E := bkt.envAt k (gOf σIB E) st'.data) hb16 hctz, hbS]
          rfl
        · dsimp only
          rw [Env.base_eq (show (bkt.envAt k (gOf σIB E) st'.data).regions[11]? =
            some (gOf σIB E 39, 32) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          rfl)
      (fun q hq => by cases hq)
      (frame_cov (A := item) (B := bkt) (mA := []) (mB := [(38, 32), (39, 32)]) rfl rfl rfl rfl
        (by rfl))
      ⟨{ toP1Base := ⟨hm.df.trans hL.df, hL.mf, hL.none, hL.g31, hL.g30, hL.g36⟩
         ne := hL.ne
         g33 := hL.g33
         tLe := hL.tLe
         j0Le := by omega
         inN := hL.inN
         tEq := hL.tEq.trans (filter_grp_eq hb0 hnone hb16.le).symm
         g41 := hL.g41
         g42 := hL.g42
         g43 := hL.g43
         g44 := hL.g44
         g45 := hL.g45
         g35 := hL.g35
         evTab := hL.evTab
         rt := ⟨σ', bl, hrt1, hT, hEv1, hAt1⟩ },
        hb16, htl, by rw [← shr_shl_eq hb0 hnone]; exact hmask, hbit, h38, h39⟩⟩)
  · -- no slot left: the next group
    have hz : (g 40).toNat % 2 ^ 16 = 0 :=
      Classical.byContradiction fun h => absurd ((cond_ne16 hc.1).mp h) (by decide)
    have hnone := none_of_zero (F := grpBits c.m0.dmem ctrl G) (j0 := j0) (hmask ▸ hz)
    have hcnt : ((fullPos c.m0.dmem ctrl N).filter (· < 16 * (G + 1))).length = t :=
      (iter_grp hL.j0Le hnone).trans hL.tEq.symm
    have hnext : 16 * (G + 1) + 16 ≤ N :=
      grp_next_in he2.nmod (by rw [hcnt]; exact Nat.lt_of_lt_of_le htl he2.count)
    have hpc' : st'.pc = Host.addrOf (k + grp.i) := hpc
    have hW := edgeOk2_within hk1
    have hkm : c.fr.Keeps st'.data := hA.kept.trans (hm.kept_ro hA.wf)
    obtain ⟨hrt1, hEv1, hAt1⟩ := loop_leaf0 he (more := []) rfl hA hm hW hrt hT hL.tLe hEv hAt
    have hg1 := he2.grp hL.ne (G + 1) hnext
    have hreg10 : (grp.envAt k (gOf [] E) st'.data).regions[10]? =
        some (ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16) := by
      show (grp.regions (gOf [] E))[10]? = _
      rw [Cut.regions_get, ← hL.g42]
      rfl
    exact .done _ (.inr ⟨_, At2.next hA hm hpc' hk1
      (fresh_area he (B := grp) (more := [(42, 16)]) rfl
        (fun j hj => by
          rcases hj with hj | ⟨h1, h2⟩
          · exact List.mem_append_left _ hj
          · obtain rfl : j = 10 := by
              simp only [grp, baseRs, List.length_append, List.length_cons, List.length_nil] at h2
              omega
            decide)
        rfl le_rfl (by show g 17 = _; exact hA.fixed.base_eq.trans rfl)
        (by show g Reg64.rdi.idx = _; exact hA.fixed.regs .rdi)
        (by show g Reg64.r9.idx = _; exact hA.fixed.regs .r9)
        (fun r hr b n hb => by
          rcases Nat.lt_or_ge r 11 with h | h
          · obtain rfl : r = 10 := by omega
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hreg10))
            exact hg1
          · rw [Cut.regions_get, List.getElem?_eq_none (by simp [grp, baseRs]; omega)] at hb
            cases hb)
        hkm)
      (fun q hq => by cases hq)
      (align10 hreg10 (al16 (he2.al hL.ne) (G + 1)))
      (frame_cov (A := item) (B := grp) (mA := []) (mB := [(42, 16)]) rfl rfl rfl rfl (by rfl))
      ⟨{ toP1Base := ⟨hm.df.trans hL.df, hL.mf, hL.none, hL.g31, hL.g30, hL.g36⟩
         ne := hL.ne
         g33 := hL.g33
         tLe := hL.tLe
         j0Le := le_rfl
         inN := hL.inN
         tEq := by
           rw [show 16 * G + 16 = 16 * (G + 1) by ring]
           exact hcnt.symm
         g41 := hL.g41
         g42 := hL.g42
         g43 := hL.g43
         g44 := hL.g44
         g45 := hL.g45
         g35 := hL.g35
         evTab := hL.evTab
         rt := ⟨σ', bl, hrt1, hT, hEv1, hAt1⟩ },
        htl, hnext⟩⟩)

/-- **`grp`'s step**: group `G + 1` empty, `grp` at `G + 1`; else its lowest full slot's bucket at
`bkt`. -/
theorem grp_step (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) {t G : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c grp (PGrp c nc hs ctrl N t G) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c grp (PGrp c nc hs ctrl N t (G + 1)) g' st') ∨
      ∃ b g', AtC k c bkt (PBkt c nc hs ctrl N t (G + 1) b) g' st') st := by
  obtain ⟨hL, htl, hnext⟩ := hA.p
  obtain ⟨hk0, hk1⟩ := ok_grp
  set E := grp.envAt k g st.data
  obtain ⟨σ', bl, hrt, hT, hEv, hAt⟩ := hL.rt
  have hhl := he2.hLt
  have hreg10 : E.regions[10]? = some (ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16) := by
    show (grp.regions g)[10]? = _
    rw [Cut.regions_get, ← hL.g42]
    rfl
  have hmerge : ((mergeGrpS 10).eval E).toNat % 2 ^ 16 = grpBits c.m0.dmem ctrl (G + 1) :=
    mergeGrp_grpBits (grp_bytes he he2 hL.ne (more := [(42, 16)]) rfl rfl hA hnext hreg10)
  have hnb : gOf σGG E 41 = ctrl - BitVec.ofNat 64 (512 * (G + 1)) := by
    show (addc (.var 41) 18446744073709551104).eval E = _
    simp only [addc, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.vars 41 = g 41 from rfl, hL.g41, next_base]
  have hn42 : gOf σGG E 42 = ctrl + BitVec.ofNat 64 (16 * (G + 1 + 1)) := by
    show E.base 10 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq hreg10, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add, show 16 * (G + 1) + 16 = 16 * (G + 1 + 1) by ring]
  refine At2.walk hp hA wGrp ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- group `G + 1` empty: on to `G + 2`
    have hz : ((mergeGrpS 10).eval E).toNat % 2 ^ 16 = 0 := (cond_merge16 hc.1).mpr rfl
    have hnone : ∀ j', 0 ≤ j' → j' < 16 → (grpBits c.m0.dmem ctrl (G + 1)).testBit j' = false :=
      none_of_zero (j0 := 0) (by rw [Nat.shiftRight_zero, Nat.shiftLeft_zero, ← hmerge]; exact hz)
    have hcnt : ((fullPos c.m0.dmem ctrl N).filter (· < 16 * (G + 1 + 1))).length = t := by
      rw [iter_grp (Nat.zero_le _) hnone, hL.tEq, show 16 * (G + 1) + 0 = 16 * G + 16 by ring]
    have hnext' : 16 * (G + 1 + 1) + 16 ≤ N :=
      grp_next_in he2.nmod (by rw [hcnt]; exact Nat.lt_of_lt_of_le htl he2.count)
    have hpc' : st'.pc = Host.addrOf (k + grp.i) := hpc
    have hW := edgeOk2_within hk0
    have hkm : c.fr.Keeps st'.data := hA.kept.trans (hm.kept_ro hA.wf)
    obtain ⟨hrt1, hEv1, hAt1⟩ :=
      loop_leaf0 he (more := [(42, 16)]) rfl hA hm hW hrt hT hL.tLe hEv hAt
    have hg2 := he2.grp hL.ne (G + 1 + 1) hnext'
    have hreg10' : (grp.envAt k (gOf σGG E) st'.data).regions[10]? =
        some (ctrl + BitVec.ofNat 64 (16 * (G + 1 + 1)), 16) := by
      show (grp.regions (gOf σGG E))[10]? = _
      rw [Cut.regions_get, ← hn42]
      rfl
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hk0
      (fresh_area he (B := grp) (more := [(42, 16)]) rfl
        (fun j hj => by
          rcases hj with hj | ⟨h1, h2⟩
          · exact List.mem_append_left _ hj
          · obtain rfl : j = 10 := by
              simp only [grp, baseRs, List.length_append, List.length_cons, List.length_nil] at h2
              omega
            decide)
        rfl le_rfl (by show g 17 = _; exact hA.fixed.base_eq.trans rfl)
        (by show g Reg64.rdi.idx = _; exact hA.fixed.regs .rdi)
        (by show g Reg64.r9.idx = _; exact hA.fixed.regs .r9)
        (fun r hr b n hb => by
          rcases Nat.lt_or_ge r 11 with h | h
          · obtain rfl : r = 10 := by omega
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hreg10'))
            exact hg2
          · rw [Cut.regions_get, List.getElem?_eq_none (by simp [grp, baseRs]; omega)] at hb
            cases hb)
        hkm)
      (fun q hq => by cases hq)
      (align10 hreg10' (al16 (he2.al hL.ne) (G + 1 + 1)))
      (frame_cov (A := grp) (B := grp) (mA := [(42, 16)]) (mB := [(42, 16)]) rfl rfl rfl rfl (by rfl))
      ⟨{ toP1Base := ⟨hm.df.trans hL.df, hL.mf, hL.none, hL.g31, hL.g30, hL.g36⟩
         ne := hL.ne
         g33 := hL.g33
         tLe := hL.tLe
         j0Le := le_rfl
         inN := hnext
         tEq := by
           rw [show 16 * (G + 1) + 16 = 16 * (G + 1 + 1) by ring]
           exact hcnt.symm
         g41 := hnb
         g42 := hn42
         g43 := hL.g43
         g44 := hL.g44
         g45 := hL.g45
         g35 := hL.g35
         evTab := hL.evTab
         rt := ⟨σ', bl, hrt1, hT, hEv1, hAt1⟩ },
        htl, hnext'⟩⟩)
  · -- a full slot in group `G + 1`: its bucket
    have hnz : ((mergeGrpS 10).eval E).toNat % 2 ^ 16 ≠ 0 :=
      fun h => absurd ((cond_merge16 hc.1).mp h) (by decide)
    have hx : ((mergeGrpS 10).eval E).toNat % 2 ^ 16 =
        grpBits c.m0.dmem ctrl (G + 1) >>> 0 <<< 0 := by
      rw [Nat.shiftRight_zero, Nat.shiftLeft_zero, hmerge]
    obtain ⟨hb0, hb16, hbit, hnone, -⟩ := iter_ctz hx hnz
    generalize hbd : (((mergeGrpS 10).eval E).setWidth 32).ctz.toNat = b at hb0 hb16 hbit hnone
    have hctz : UnOp.apply .ctz .W32 ((mergeGrpS 10).eval E) = BitVec.ofNat 64 b := by
      rw [ctz32_apply, hbd]
    have hpc' : st'.pc = Host.addrOf (k + bkt.i) := hpc
    have hW := edgeOk2_within hk1
    have htG : t = ((fullPos c.m0.dmem ctrl N).filter (· < 16 * (G + 1) + 0)).length := by
      rw [hL.tEq, show 16 * (G + 1) + 0 = 16 * G + 16 by ring]
    obtain ⟨hget, -⟩ := iter_bkt (N := N) (d := c.m0.dmem) (ctrl := ctrl) hnext hb0 hb16 hbit hnone
    rw [← htG] at hget
    have hpos : (fullPos c.m0.dmem ctrl N).getD t 0 = 16 * (G + 1) + b := by
      simp [List.getD_eq_getElem?_getD, hget]
    have hbS : (bktAt (mergeGrpS 10) nextBaseS).eval E =
        ctrl - BitVec.ofNat 64 (512 * (G + 1)) - BitVec.ofNat 64 (32 * b) := by
      simp only [bktAt, Sym.eval]
      rw [hctz, shl5_32 hb16, show nextBaseS.eval E = gOf σGG E 41 from rfl, hnb]
      simp only [BinOp.apply, low_W64, ext_W64]
    have h38 : gOf σGB E 38 = bucketAt c ctrl N t := by
      show (addc (bktAt (mergeGrpS 10) nextBaseS) 18446744073709551584).eval E = _
      simp only [addc, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hbS, bkt_addr, bucketAt, hpos]
    have h39 : gOf σGB E 39 = g 34 + BitVec.ofNat 64 (32 * t) :=
      evS_eval (E := E) hL.g45 (by omega)
    obtain ⟨-, harea, hres, hvec, -, -⟩ := he2.bkt t htl
    have hX : (g 34, 32 * hs.length) ∈ (g 34, 32 * hs.length) :: bl := List.mem_cons_self
    obtain ⟨hrt1, hEv1, hAt1⟩ :=
      loop_leaf0 he (more := [(42, 16)]) rfl hA hm hW hrt hT hL.tLe hEv hAt
    obtain ⟨hsnw, hsmap, hsheap, -⟩ := slot_heap hrt1 hX (o := 32 * t) (n := 32)
      (by dsimp only; omega) (by decide)
    have hkm : c.fr.Keeps st'.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hal : bkt.aliases = [(bktS, 10, 32), (evS, 11, 0)] := rfl
    refine .done _ (.inr ⟨b, _, At2.next hA hm hpc' hk1
      (fresh_mix he (B := bkt) (more := [(38, 32), (39, 32)]) rfl rfl (by decide)
        (fun j hj => by
          rcases hj with hj | rfl
          · exact List.mem_append_left _ hj
          · decide)
        rfl le_rfl (by show g 17 = _; exact hA.fixed.base_eq.trans rfl)
        (by show g Reg64.rdi.idx = _; exact hA.fixed.regs .rdi)
        (by show g Reg64.r9.idx = _; exact hA.fixed.regs .r9)
        (fun r hr b2 n2 hb2 => base_clean he (more := [(42, 16)]) rfl rfl hA hr
          ((regions_base (A := grp) (B := bkt) (mA := [(42, 16)]) (mB := [(38, 32), (39, 32)])
            (g := g) (g' := gOf σGB E) rfl rfl (fun p hp => by
              simp only [baseRs, List.mem_cons, List.mem_nil_iff, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
            hr).symm.trans hb2))
        (fun b2 n2 hb2 => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (hb2.symm.trans (show (bkt.regions (gOf σGB E))[10]? = some (gOf σGB E 38, 32) from rfl)))
          rw [h38]
          exact ⟨harea, hres, hvec⟩)
        (fun b2 n2 hb2 => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (hb2.symm.trans (show (bkt.regions (gOf σGB E))[11]? = some (gOf σGB E 39, 32) from rfl)))
          rw [h39]
          exact ⟨hsnw, hsmap, hsheap⟩)
        hkm)
      (fun q hq => by
        rw [hal] at hq
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · dsimp only
          rw [Env.base_eq (show (bkt.envAt k (gOf σGB E) st'.data).regions[10]? =
            some (gOf σGB E 38, 32) from rfl)]
          show bktS.eval (bkt.envAt k (gOf σGB E) st'.data) =
            (addc (bktAt (mergeGrpS 10) nextBaseS) 18446744073709551584).eval E + BitVec.ofInt 64 32
          simp only [addc, Sym.eval, BinOp.apply, low_W64, ext_W64]
          rw [← end_32, bktS_eval (E := bkt.envAt k (gOf σGB E) st'.data) hb16 hctz, hbS]
          exact congrArg (· - BitVec.ofNat 64 (32 * b)) hnb
        · dsimp only
          rw [Env.base_eq (show (bkt.envAt k (gOf σGB E) st'.data).regions[11]? =
            some (gOf σGB E 39, 32) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          rfl)
      (fun q hq => by cases hq)
      (frame_cov (A := grp) (B := bkt) (mA := [(42, 16)]) (mB := [(38, 32), (39, 32)]) rfl rfl
        rfl rfl (by rfl))
      ⟨{ toP1Base := ⟨hm.df.trans hL.df, hL.mf, hL.none, hL.g31, hL.g30, hL.g36⟩
         ne := hL.ne
         g33 := hL.g33
         tLe := hL.tLe
         j0Le := by omega
         inN := hnext
         tEq := htG.trans (filter_grp_eq hb0 hnone hb16.le).symm
         g41 := hnb
         g42 := hn42
         g43 := hL.g43
         g44 := hL.g44
         g45 := hL.g45
         g35 := hL.g35
         evTab := hL.evTab
         rt := ⟨σ', bl, hrt1, hT, hEv1, hAt1⟩ },
        hb16, htl, by rw [← shr_shl_eq hb0 hnone]; exact hx, hbit, h38, h39⟩⟩)

end

#guard_axioms item_step
#guard_axioms grp_step

end ProverX64V3Clmul.Execute.ExecOnce
