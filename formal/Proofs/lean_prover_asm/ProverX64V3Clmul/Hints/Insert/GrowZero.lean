module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Insert.GrowCuts

/-!
# `Index::insert`'s growth: zeroing the new slots (x86-64)

After `malloc(32 n)`, the code zeroes the `2 n` new slots (key and exponent), eight at a time
(`40`, `l13C`) then one at a time (`61`, `l14C`), the last one after the loop. `ZI j`: the new
block tracked, the `Index` as at the entry, the first `j` new slots zero. `zi_step`: a walk that
writes zero slots in a window of the new block keeps `ZI`.
-/

namespace ProverX64V3Clmul.Hints.Insert

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

@[expose] public section

/-- The outer memory and the heap of the growth's cuts. -/
abbrev OG (S : Nat) (σ : RtState) (m0 : MachineData) (hc : IndexHdr) (t : Index) :
    BitVec 64 → Prop := OutI S σ m0 (hc.blocks t.slots.size)
abbrev HG (S : Nat) (σ : RtState) (m0 : MachineData) (hc : IndexHdr) (t : Index) :
    (Nat → BitVec 64) → BitVec 64 → Prop := HI S σ m0 (hc.blocks t.slots.size)

/-- The new slots' block. -/
abbrev nblk (g : Nat → BitVec 64) (t : Index) : Region := (g 29, 32 * t.slots.size)

/-- **Zeroing the new slots**, `j` done. -/
structure ZI [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (j : Nat) : Prop where
  n : g 21 = BitVec.ofNat 64 t.slots.size
  n58 : t.slots.size < 2 ^ 58
  blk : g 29 ≠ 0
  gc : GC rt S σ hc t m0 (LS σ [] [nblk g t]) (nblk g t :: hc.blocks t.slots.size) d
  idx : IndexAt d.dmem (aOf m0) hc t
  zero : ∀ i < j, SlotAt d.dmem (g 29 + BitVec.ofNat 64 (16 * i)) (0, 0)

/-- At `40`: `j` done, the window at slot `j`, `v38` slots left to the unrolled loop. -/
def P13 [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ j, ZI rt S σ hc t m0 g d j ∧ g 30 = g 29 + BitVec.ofNat 64 (16 * j) ∧
    (g 38).toNat % 8 = 0 ∧ 8 ≤ (g 38).toNat ∧
    j + (g 38).toNat + (2 * t.slots.size - 1) % 8 + 1 = 2 * t.slots.size

/-- At `61`: `j` done, the window at slot `j`, `v40` slots left before the last. -/
def P14 [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ j, ZI rt S σ hc t m0 g d j ∧ g 31 = g 29 + BitVec.ofNat 64 (16 * j) ∧
    1 ≤ (g 40).toNat ∧ j + (g 40).toNat + 1 = 2 * t.slots.size

end

public section

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat}

omit [Host] in
/-- A slot where memory agrees on its 12 bytes. -/
theorem SlotAt.of_agree {d d' : DataMem} {p : BitVec 64} {e : K × Nat} (h : SlotAt d p e)
    (hag : ∀ j < 12, d'.get? (p + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) :
    SlotAt d' p e := by
  refine ⟨h.1.of_agree fun j hj ↦ hag j (by omega), h.2.of_agree fun j hj ↦ ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hag (8 + j) (by omega)

omit [Host] in
/-- Slot `s` of the slots from slot `j`: slot `j + s`. -/
theorem slot_off {d : DataMem} {b : BitVec 64} {j s : Nat} {e : K × Nat}
    (h : SlotAt d (b + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 (16 * s)) e) :
    SlotAt d (b + BitVec.ofNat 64 (16 * (j + s))) e := by
  rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]; exact h

/-- **A zero slot a walk wrote**, slot `s` of a region. -/
theorem zslot {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hr : env.regions[r]? = some (b, sz)) {s : Nat}
    (hs : 16 * s + 12 ≤ sz)
    (hk : ∀ i < 8, findWrite r (16 * s + i) S'.mem = some (.lit 0, i))
    (hx : ∀ i < 4, findWrite r (16 * s + 8 + i) S'.mem = some (.lit 0, i)) :
    SlotAt d.dmem (b + BitVec.ofNat 64 (16 * s)) (0, 0) := by
  have h1 := wordAt_of_bytes (hm.bytesAt_write hr (by omega) hk)
  have h2 := wordAt_of_bytes (hm.bytesAt_write hr (by omega) hx)
  have e0 : ((Sym.lit 0).eval env).toNat = 0 := rfl
  rw [e0, Nat.zero_mod] at h1 h2
  refine ⟨h1, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h2

omit [Host] in
theorem zw_spec {S' : SState} {r ns : Nat} (h : ZW S' r ns = true) {s : Nat} (hs : s < ns) :
    (∀ i < 8, findWrite r (16 * s + i) S'.mem = some (.lit 0, i)) ∧
      ∀ i < 4, findWrite r (16 * s + 8 + i) S'.mem = some (.lit 0, i) := by
  unfold ZW at h
  have := List.all_eq_true.mp h s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact ⟨this.1, this.2⟩

omit [Host] in
/-- A write in region `5` only, as numbers. -/
theorem lim5 {env : Env} {lim : List (Nat × Nat × Nat)} {w : Nat} (hl : limOk w lim = true)
    (hl5 : lim.all (·.1 == 5) = true) {q : BitVec 64} (hq : InLim env lim q) :
    ∃ b n, env.regions[5]? = some (b, n) ∧ b.toNat ≤ q.toNat ∧ q.toNat < b.toNat + w := by
  obtain ⟨pr, hpr, b, sz, hb, hlo, hhi⟩ := hq
  have h5 := List.all_eq_true.mp hl5 pr hpr
  unfold limOk at hl
  have hw := List.all_eq_true.mp hl pr hpr
  simp only [beq_iff_eq] at h5
  simp only [h5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  rw [h5] at hb
  refine ⟨b, sz, hb, by omega, ?_⟩
  rcases hw with (⟨h, -⟩ | ⟨h, -⟩) | ⟨-, hw⟩ <;> omega

/-- The new block: not wrapping, apart from the `Index` and the old blocks. -/
theorem nblk_apart {Q : RtState → Prop} {g : Nat → BitVec 64} {d : MachineData}
    {bs : List Region} (gc : GC rt S σ hc t m0 Q (nblk g t :: bs) d) :
    (g 29).toNat + 32 * t.slots.size ≤ 2 ^ 64 ∧
      Apart (aOf m0) indexBytes (g 29) (32 * t.slots.size) ∧
      ∀ r ∈ bs, Apart (g 29) (32 * t.slots.size) r.1 r.2 := by
  obtain ⟨hnw, hpw⟩ := gc.apart
  refine ⟨hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), ?_,
    fun r hr ↦ ?_⟩
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ (List.mem_cons_self ..)
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 r hr

/-- **A zeroing walk**: from `ZI j`, a walk whose writes are zero slots `j` to `j + ns` in a window
(region `5`, at slot `j`) of the new block keeps `ZI (j + ns)`. -/
theorem zi_step {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtI k S σ m0 (hc.blocks t.slots.size) c P g st)
    {j : Nat} (z : ZI rt S σ hc t m0 g st.data j) (hrs : c.rs.take 5 = base5) {w : Nat}
    (h5 : ∀ b n, (c.envAt k g st.data).regions[5]? = some (b, n) →
      b = g 29 + BitVec.ofNat 64 (16 * j) ∧ n = w ∧ 16 * j + w ≤ 32 * t.slots.size)
    {S' : SState} (hm : Match (c.envAt k g st.data) S' st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S' lim = true) (hl : limOk w lim = true) (hl5 : lim.all (·.1 == 5) = true)
    {ns : Nat} (hz : ZW S' 5 ns = true) (hns : 16 * ns ≤ w)
    (h5e : 0 < ns → ∃ b n, (c.envAt k g st.data).regions[5]? = some (b, n))
    (hlab : c.S.labels = labs) (h21 : g' 21 = g 21) (h29 : g' 29 = g 29) :
    ZI rt S σ hc t m0 g' st'.data (j + ns) := by
  have hB := base5_ghosts hA hrs hlab
  obtain ⟨hnw, hiA, hoA⟩ := nblk_apart z.gc
  have hsA := hoA _ (List.mem_cons_self ..)
  have htA := hoA _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hIB : indexBytes = 56 := rfl
  unfold Apart at hiA hsA htA
  dsimp only at hsA htA
  -- A write is in the window, inside the new block.
  have hwin : ∀ q, InLim (c.envAt k g st.data) lim q →
      (g 29).toNat + 16 * j ≤ q.toNat ∧ q.toNat < (g 29).toNat + 16 * j + w ∧
        16 * j + w ≤ 32 * t.slots.size := fun q hq ↦ by
    obtain ⟨b, n, hb, h1, h2⟩ := lim5 hl hl5 hq
    obtain ⟨rfl, rfl, hjw⟩ := h5 b n hb
    rw [toNat_off (by omega)] at h1 h2
    exact ⟨h1, h2, hjw⟩
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have gc' : GC rt S σ hc t m0 (LS σ [] [nblk g t]) (nblk g t :: hc.blocks t.slots.size)
      st'.data := by
    refine GC.walk hA z.gc hrs hB (fun b n hb q hq ↦ ?_) hm hw hl
    obtain ⟨rfl, rfl, hjw⟩ := h5 b n hb
    have hq0 := hq
    unfold InRange at hq0
    refine ⟨inRegions_of_win (List.mem_cons_self ..) hnw hjw hq, fun hq' ↦ ?_⟩
    rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)] at hq
    rw [Runtime.inRange_iff (by have := z.gc.geo.sl; omega)] at hq'
    omega
  have hag : ∀ q, InRange (aOf m0) indexBytes q ∨ InRegions (hc.blocks t.slots.size) q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hso q fun hx ↦ by
    have := hwin q hx
    have G := z.gc.geo
    rcases hq with hq | hq
    · rw [Runtime.inRange_iff G.a] at hq; omega
    · have := inRegions_blocks G.sl G.t hq; omega
  have hn : 1 ≤ t.slots.size := by have := two_le_size z.gc.pre.2.2.2.1; omega
  have e : nblk g' t = nblk g t := by simp only [nblk, h29]
  refine ⟨h21 ▸ z.n, z.n58, h29 ▸ z.blk, e ▸ gc', IndexAt.of_agree z.idx hag, fun i hi ↦ ?_⟩
  rw [h29]
  by_cases hij : i < j
  · refine SlotAt.of_agree (z.zero i hij) fun jj hjj ↦ hso _ fun hx ↦ ?_
    have := hwin _ hx
    rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)] at this
    omega
  · obtain ⟨b, n, hb⟩ := h5e (by omega)
    obtain ⟨rfl, rfl, hjw⟩ := h5 b n hb
    obtain ⟨hk8, hx4⟩ := zw_spec hz (s := i - j) (by omega)
    have := zslot hm hb (by omega) hk8 hx4
    have h' := slot_off this
    rwa [Nat.add_sub_of_le (Nat.le_of_not_lt hij)] at h'

omit [Host] in
/-- Adding `2^w - c` is subtracting `c`, generic in the width (no `2^64`-sized literal). -/
theorem ofNat_add_neg {w a c : Nat} (hc : c ≤ a) (ha : a < 2 ^ w) :
    BitVec.ofNat w a + BitVec.ofNat w (2 ^ w - c) = BitVec.ofNat w (a - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (a := a - c) (by omega), Nat.add_mod_mod,
    show a + (2 ^ w - c) = (a - c) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

omit [Host] in
theorem land_mask8 {x : Nat} (hx : x < 2 ^ 64) : x &&& 18446744073709551608 = x - x % 8 := by
  have e : x - x % 8 = (x / 2 ^ 3) * 2 ^ 3 := by omega
  have m : (18446744073709551608 : Nat) = (2 ^ 61 - 1) * 2 ^ 3 := by norm_num
  rw [e, m]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
  by_cases hi : 3 ≤ i
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow, Nat.sub_add_cancel hi]
    by_cases h64 : i < 64
    · simp [hi, show i - 3 < 61 by omega]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
  · simp [hi]

section
variable {E : Env} {N : Nat} (hv : E.vars 21 = BitVec.ofNat 64 N) (hN : 2 ≤ N) (h58 : N < 2 ^ 58)
include hv hN h58

omit hN h58 in
theorem ev_n2 : n2S.eval E = BitVec.ofNat 64 (2 * N) := by
  simp only [n2S, nS, Sym.eval, BinOp.apply, low_W64, ext_W64, hv]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

theorem ev_n2m1 : n2m1S.eval E = BitVec.ofNat 64 (2 * N - 1) := by
  simp only [n2m1S, n2S, nS, Sym.eval, BinOp.apply, low_W64, ext_W64, hv]
  rw [← BitVec.ofNat_add, show N + N = 2 * N by omega,
    show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, ofNat_add_neg (by omega) (by omega)]

theorem ev_n2m2 : (Sym.bin .add .W64 n2S (.lit 18446744073709551614)).eval E =
    BitVec.ofNat 64 (2 * N - 2) := by
  simp only [n2S, nS, Sym.eval, BinOp.apply, low_W64, ext_W64, hv]
  rw [← BitVec.ofNat_add, show N + N = 2 * N by omega,
    show (18446744073709551614 : Nat) = 2 ^ 64 - 2 from rfl, ofNat_add_neg (by omega) (by omega)]

theorem ev_rem : remS.eval E = BitVec.ofNat 64 ((2 * N - 1) % 8) := by
  have h1 := ev_n2m1 hv hN h58
  simp only [remS] at *
  simp only [Sym.eval, BinOp.apply, UnOp.apply, h1]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hx64 : 2 * N - 1 < 2 ^ 64 := by omega
  have h7 : (7 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 3 - 1 := by norm_num
  have hlt : (2 * N - 1) % 2 ^ 32 < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hlt, Nat.mod_mod, h7, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 3 ∣ 2 ^ 32)]
  omega

theorem ev_and8 : (Sym.bin .and .W64 n2m1S (.lit 18446744073709551608)).eval E =
    BitVec.ofNat 64 (2 * N - 1 - (2 * N - 1) % 8) := by
  have h1 := ev_n2m1 hv hN h58
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : 2 * N - 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by norm_num : (18446744073709551608 : Nat) < 2 ^ 64),
    land_mask8 (by omega), Nat.mod_eq_of_lt (a := 2 * N - 1 - (2 * N - 1) % 8) (b := 2 ^ 64)
      (by omega)]

end

/-- The window at slot `j` of the new block is the run's. -/
theorem ZI.win_rw (hC : C.OkW) {g : Nat → BitVec 64} {d : MachineData} {j w : Nat} (z : ZI C.rt S σ hc t m0 g d j)
    {R : List (BitVec 64 × Nat)} (h5 : R[5]? = some (g 29 + BitVec.ofNat 64 (16 * j), w)) (hw : 16 * j + w ≤ 32 * t.slots.size) :
    ∀ b n, R[5]? = some (b, n) → ∀ i < n, C.Rd d.dmem (b + BitVec.ofNat 64 i) ∧ C.Wr d.dmem (b + BitVec.ofNat 64 i) := by
  intro b n hb i hi
  rw [h5, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact z.gc.blk_rw hC (inRegions_of_win (List.mem_cons_self ..) (nblk_apart z.gc).1 hw (inRange_off0 hi))

/-- `B5` for ghosts that keep the five bases. -/
theorem B5.keep {g g' : Nat → BitVec 64} (h : B5 m0 g) (h17 : g' 17 = g 17)
    (hdi : g' Reg64.rdi.idx = g Reg64.rdi.idx) (h18 : g' 18 = g 18) (h19 : g' 19 = g 19)
    (h20 : g' 20 = g 20) : B5 m0 g' :=
  ⟨h17 ▸ h.f, hdi ▸ h.a, h18 ▸ h.m, h19 ▸ h.c, h20 ▸ h.r⟩

/-- The window's fresh region at slot `j` of the new block, for `ZI`. -/
theorem zi_fresh {B : Cut2} {g' : Nat → BitVec 64} {d' : MachineData} {j w : Nat}
    (z : ZI rt S σ hc t m0 g' d' j) (hrs : B.rs.take 5 = base5) (hlen : B.rs.length = 6)
    (hborn : 5 ∈ B.born) (hB : B5 m0 g') (hw : 0 < w) (how : 16 * j + w ≤ 32 * t.slots.size)
    (h5 : (B.regions g')[5]? = some (g' 29 + BitVec.ofNat 64 (16 * j), w)) :
    Fresh2 m0 d' (OG S σ m0 hc t) B g' 5 :=
  win_fresh hrs hlen hborn hB z.gc (List.mem_cons_self ..) hw how h5

/-- **From `28`, after `malloc`**: a stop (no block), the unrolled loop, or the remainder loop. -/
theorem edgeM (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) mC (PM C.rt S σ hc t m0) g st) :
    Eventually C.tr (fun st' ↦ AllocAbort st' ∨
      (∃ g', AtI k S σ m0 (hc.blocks t.slots.size) l13C (P13 C.rt S σ hc t m0) g' st') ∨
      ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) l14C (P14 C.rt S σ hc t m0) g' st') st := by
  obtain ⟨hpre, h21, h58, hdf, hnull, hz⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have hv : (mC.envAt k g st.data).vars 21 = BitVec.ofNat 64 t.slots.size := h21
  have hnone : ∀ b n, (mC.envAt k g st.data).regions[5]? = some (b, n) →
      b = g 29 + BitVec.ofNat 64 (16 * 0) ∧ n = 0 ∧ 16 * 0 + 0 ≤ 32 * t.slots.size :=
    fun b n h ↦ by cases h
  -- With a block: the zeroing's start.
  have hstart : ∀ {S' : SState} {st' : MachineState}, Match (mC.envAt k g st.data) S' st'.data →
      S'.mem = [] → g 29 ≠ 0 → ∀ g' : Nat → BitVec 64, g' 21 = g 21 → g' 29 = g 29 →
      ZI C.rt S σ hc t m0 g' st'.data 0 := fun {S'} {st'} hm hmem h29 g' e21 e29 ↦ by
    obtain ⟨gc, hidx⟩ := hz h29
    have z0 : ZI C.rt S σ hc t m0 g st.data 0 :=
      ⟨h21, h58, h29, gc, hidx, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    have hw : writesWithin S' [] = true := by unfold writesWithin; rw [hmem]; rfl
    have hz0 : ZW S' 5 0 = true := by unfold ZW; rfl
    exact zi_step hA z0 rfl hnone hm hw (by decide) (by decide) hz0 (Nat.le_refl _)
      (fun h ↦ absurd h (Nat.lt_irrefl 0)) rfl e21 e29
  refine At2.walkE hC.toOk hp hA (cut_in (c := mC) hC hac hpre rfl (by decide) (by decide) hB (fun b n h ↦ by cases h)) wM ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ (stop_leaf hC hp hA rfl (fun i hi ↦ by rw [hB.f]; exact hac.frame hC hpre.1.1.1 hpre.1.1.2.1 (by omega))
        hm wM_S0_rsp s177 hpc).monoR fun _ h ↦ .inl (.of_raw h.1 (fun h0 ↦
          let ⟨_, hv, hne⟩ := s177_rdi; hne ((h.2 _ hv).symm.trans h0))
          (hnull (by
            have h := hcs.1
            simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
            exact h))),
      fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  all_goals
    have h29 : g 29 ≠ 0 := by
      have h := hcs.2.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64,
        BitVec.and_self, beq_eq_false_iff_ne] at h
      exact h
    obtain ⟨gc, -⟩ := hz h29
    have hN := two_le_size gc.pre.2.2.2.1
    have hult := hcs.1
    have e := ev_n2m2 hv hN h58
    simp only [n2S, nS] at e
    have h2N : (2 * t.slots.size - 2) % 2 ^ 64 = 2 * t.slots.size - 2 := Nat.mod_eq_of_lt (by omega)
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, e] at hult
    simp only [Sym.eval, BitVec.toNat_ofNat, h2N] at hult
  · -- The remainder loop at its start.
    have z' := hstart hm (wM_writes.1) h29 (gOf σ14 (mC.envAt k g st.data)) rfl rfl
    have hB' := hB.keep (g' := gOf σ14 (mC.envAt k g st.data)) rfl rfl rfl rfl rfl
    have h31 : gOf σ14 (mC.envAt k g st.data) 31 =
        gOf σ14 (mC.envAt k g st.data) 29 + BitVec.ofNat 64 (16 * 0) :=
      (BitVec.add_zero _).symm
    have h40 : gOf σ14 (mC.envAt k g st.data) 40 = BitVec.ofNat 64 ((2 * t.slots.size - 1) % 8) :=
      ev_rem hv hN h58
    have hlt : 2 * t.slots.size - 2 < 7 := by simpa using hult
    have hr : (2 * t.slots.size - 1) % 8 = 2 * t.slots.size - 1 := Nat.mod_eq_of_lt (by omega)
    have h40n : (gOf σ14 (mC.envAt k g st.data) 40).toNat = 2 * t.slots.size - 1 := by
      rw [h40, BitVec.toNat_ofNat, hr, Nat.mod_eq_of_lt (by omega)]
    have hfr := zi_fresh (B := l14C) z' rfl rfl (by decide) hB' (w := 32) (by decide) (by omega)
      (by rw [← h31]; rfl)
    have hcov : ∀ a, InLim (mC.envAt k g st.data) (mC.dirty ++ []) a ∨ HG S σ m0 hc t g a →
        InLim (l14C.envAt k (gOf σ14 (mC.envAt k g st.data)) st'.data) l14C.dirty a ∨
          HG S σ m0 hc t (gOf σ14 (mC.envAt k g st.data)) a := by
      intro a h
      rcases h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) cov_M14 (by rwa [List.append_nil] at h))
      · exact .inr h
    have hP : P14 C.rt S σ hc t m0 (gOf σ14 (mC.envAt k g st.data)) st'.data :=
      ⟨0, z', h31, by omega, by omega⟩
    have hm' : Match (mC.envAt k g st.data) wM.S1 st'.data := hm
    have hpc' : st'.pc = Host.addrOf (k + l14C.i) := hpc
    exact .done _ (.inr (.inr ⟨_, hA.nextF (k0 := 18) (σ := σ14) (p := 5) (lim := []) (B := l14C)
      (H' := HG S σ m0 hc t) (P' := P14 C.rt S σ hc t m0) hm' hpc' ok_wM_14 hfr
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hcov hP⟩))
  · -- The unrolled loop at its start.
    have z' := hstart hm (wM_writes.2) h29 (gOf σ13 (mC.envAt k g st.data)) rfl rfl
    have hB' := hB.keep (g' := gOf σ13 (mC.envAt k g st.data)) rfl rfl rfl rfl rfl
    have h30 : gOf σ13 (mC.envAt k g st.data) 30 =
        gOf σ13 (mC.envAt k g st.data) 29 + BitVec.ofNat 64 (16 * 0) :=
      (BitVec.add_zero _).symm
    have h38 : gOf σ13 (mC.envAt k g st.data) 38 =
        BitVec.ofNat 64 (2 * t.slots.size - 1 - (2 * t.slots.size - 1) % 8) := ev_and8 hv hN h58
    have hge : ¬ 2 * t.slots.size - 2 < 7 := by simpa using hult
    have h38n : (gOf σ13 (mC.envAt k g st.data) 38).toNat =
        2 * t.slots.size - 1 - (2 * t.slots.size - 1) % 8 := by
      rw [h38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hfr := zi_fresh (B := l13C) z' rfl rfl (by decide) hB' (w := 128) (by decide) (by omega)
      (by rw [← h30]; rfl)
    have hcov : ∀ a, InLim (mC.envAt k g st.data) (mC.dirty ++ []) a ∨ HG S σ m0 hc t g a →
        InLim (l13C.envAt k (gOf σ13 (mC.envAt k g st.data)) st'.data) l13C.dirty a ∨
          HG S σ m0 hc t (gOf σ13 (mC.envAt k g st.data)) a := by
      intro a h
      rcases h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) cov_M13 (by rwa [List.append_nil] at h))
      · exact .inr h
    have hP : P13 C.rt S σ hc t m0 (gOf σ13 (mC.envAt k g st.data)) st'.data :=
      ⟨0, z', h30, by omega, by omega, by omega⟩
    have hm' : Match (mC.envAt k g st.data) wM.S2 st'.data := hm
    have hpc' : st'.pc = Host.addrOf (k + l13C.i) := hpc
    exact .done _ (.inr (.inl ⟨_, hA.nextF (k0 := 18) (σ := σ13) (p := 5) (lim := []) (B := l13C)
      (H' := HG S σ m0 hc t) (P' := P13 C.rt S σ hc t m0) hm' hpc' ok_wM_13 hfr
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hcov hP⟩))

/-- **A window's write is the heap's**: a byte of a walk's writes in region `5`, a window into a
tracked block. -/
theorem win_hg {Q : RtState → Prop} {bs : List Region} {d : MachineData}
    (gc : GC rt S σ hc t m0 Q bs d) {blk : BitVec 64} {N o w : Nat} (hbk : (blk, N) ∈ bs)
    (how : o + w ≤ N) {env : Env} (hb5 : env.regions[5]? = some (blk + BitVec.ofNat 64 o, w))
    {lim : List (Nat × Nat × Nat)} (hl : limOk w lim = true) (hl5 : lim.all (·.1 == 5) = true)
    {g' : Nat → BitVec 64} {a : BitVec 64} (ha : InLim env lim a) : HG S σ m0 hc t g' a := by
  obtain ⟨σc, -, -, hbl, -, -⟩ := gc.run
  have hnw : blk.toNat + N ≤ 2 ^ 64 := (hbl _ hbk).2.2
  obtain ⟨b, n, hb, h1, h2⟩ := lim5 hl hl5 ha
  rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hw : 0 < w := by omega
  have ho : (blk + BitVec.ofNat 64 o).toNat = blk.toNat + o := toNat_off (by omega)
  have hin : InRange (blk + BitVec.ofNat 64 o) w a := by
    rw [Runtime.inRange_iff (by rw [ho]; omega)]; exact ⟨h1, h2⟩
  rcases gc.src a (inRegions_of_win hbk hnw how hin) with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr h))

/-- **The unrolled loop's step**: eight slots zeroed; the loop again, fewer left, or the remainder
loop. -/
theorem edge13 (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) l13C (P13 C.rt S σ hc t m0) g st) :
    Eventually C.tr (fun st' ↦
      (∃ g', AtI k S σ m0 (hc.blocks t.slots.size) l13C (P13 C.rt S σ hc t m0) g' st' ∧
        (g' 38).toNat < (g 38).toNat) ∨
      ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) l14C (P14 C.rt S σ hc t m0) g' st') st := by
  obtain ⟨j, z, h30, hm8, h8, heq⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have hN := two_le_size z.gc.pre.2.2.2.1
  have hv : (l13C.envAt k g st.data).vars 21 = BitVec.ofNat 64 t.slots.size := z.n
  have hb5 : (l13C.envAt k g st.data).regions[5]? = some (g 29 + BitVec.ofNat 64 (16 * j), 128) := by
    rw [← h30]; rfl
  have hstep : ∀ {st' : MachineState}, Match (l13C.envAt k g st.data) w13.S0 st'.data →
      ∀ g' : Nat → BitVec 64, g' 21 = g 21 → g' 29 = g 29 →
      ZI C.rt S σ hc t m0 g' st'.data (j + 8) := fun {st'} hm g' e21 e29 ↦
    zi_step hA z rfl (w := 128) (fun b n h ↦ by
        rw [hb5, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.symm, by omega⟩) hm w13_S0_writes (by decide) (by decide)
      w13_S0_zero (by decide) (fun _ ↦ ⟨_, _, hb5⟩) rfl e21 e29
  -- The window `128` bytes on.
  have hnext : ((Sym.ptr 5 128).eval (l13C.envAt k g st.data)) =
      g 29 + BitVec.ofNat 64 (16 * (j + 8)) := by
    show (l13C.envAt k g st.data).base 5 + BitVec.ofInt 64 128 = _
    rw [Env.base_eq hb5, BitVec.add_assoc, show BitVec.ofInt 64 128 = BitVec.ofNat 64 128 from rfl,
      ← BitVec.ofNat_add, show 16 * j + 128 = 16 * (j + 8) by omega]
  have hm38 : (BitVec.ofNat 64 18446744073709551608 + g 38).toNat = (g 38).toNat - 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (g 38).isLt
    omega
  have hcond : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 38))
      (.lit 0))).eval (l13C.envAt k g st.data) = b →
      (b = true ↔ (g 38).toNat ≠ 8) := fun b h ↦ by
    rw [← h]
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro hne he
      apply hne
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      show (18446744073709551608 % 2 ^ 64 + (g 38).toNat) % 2 ^ 64 = 0 % 2 ^ 64
      omega
    · intro hne he
      apply hne
      have h1 := congrArg BitVec.toNat he
      have hv38 : (l13C.envAt k g st.data).vars 38 = g 38 := rfl
      rw [hv38, show (18446744073709551608#64 : BitVec 64) = BitVec.ofNat 64 18446744073709551608
        from rfl, hm38] at h1
      show (g 38).toNat = 8
      have h0 : (BitVec.ofNat 64 0).toNat = 0 := rfl
      omega
  refine At2.walkE hC.toOk hp hA (cut_in (c := l13C) hC hac z.gc.pre rfl (by decide) (by decide) hB (z.win_rw hC hb5 (by omega))) w13 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · -- Slots left: the loop again.
    have hne := (hcond _ hcs.1).mp rfl
    have z' := hstep hm (gOf σ13s (l13C.envAt k g st.data)) rfl rfl
    have hB' := hB.keep (g' := gOf σ13s (l13C.envAt k g st.data)) rfl rfl rfl rfl rfl
    have h30' : gOf σ13s (l13C.envAt k g st.data) 30 =
        gOf σ13s (l13C.envAt k g st.data) 29 + BitVec.ofNat 64 (16 * (j + 8)) := hnext
    have h38' : (gOf σ13s (l13C.envAt k g st.data) 38).toNat = (g 38).toNat - 8 := hm38
    have hfr := zi_fresh (B := l13C) z' rfl rfl (by decide) hB' (w := 128) (by decide) (by omega)
      (by rw [← h30']; rfl)
    have hcov : ∀ a, InLim (l13C.envAt k g st.data) (l13C.dirty ++ lim13) a ∨ HG S σ m0 hc t g a →
        InLim (l13C.envAt k (gOf σ13s (l13C.envAt k g st.data)) st'.data) l13C.dirty a ∨
          HG S σ m0 hc t (gOf σ13s (l13C.envAt k g st.data)) a := by
      intro a h
      rcases h with h | h
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) cov_13 h)
        · exact .inr (win_hg z.gc (List.mem_cons_self ..) (o := 16 * j) (by omega) hb5
            (by decide) (by decide) h)
      · exact .inr h
    have hP : P13 C.rt S σ hc t m0 (gOf σ13s (l13C.envAt k g st.data)) st'.data :=
      ⟨j + 8, z', h30', by omega, by omega, by omega⟩
    have hm' : Match (l13C.envAt k g st.data) w13.S0 st'.data := hm
    have hpc' : st'.pc = Host.addrOf (k + l13C.i) := hpc
    exact .done _ (.inl ⟨_, hA.nextF (k0 := 18) (σ := σ13s) (p := 5) (lim := lim13) (B := l13C)
      (H' := HG S σ m0 hc t) (P' := P13 C.rt S σ hc t m0) hm' hpc' ok_w13_13 hfr
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hcov hP, by omega⟩)
  · -- The unrolled loop done: the remainder loop.
    have h8' : (g 38).toNat = 8 := by
      by_contra hne
      exact absurd ((hcond _ hcs.1).mpr hne) (by decide)
    have z' := hstep hm (gOf σ13e (l13C.envAt k g st.data)) rfl rfl
    have hB' := hB.keep (g' := gOf σ13e (l13C.envAt k g st.data)) rfl rfl rfl rfl rfl
    have h31' : gOf σ13e (l13C.envAt k g st.data) 31 =
        gOf σ13e (l13C.envAt k g st.data) 29 + BitVec.ofNat 64 (16 * (j + 8)) := hnext
    have h40' : (gOf σ13e (l13C.envAt k g st.data) 40).toNat = (2 * t.slots.size - 1) % 8 := by
      show (remS.eval (l13C.envAt k g st.data)).toNat = _
      rw [ev_rem hv hN z.n58, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hfr := zi_fresh (B := l14C) z' rfl rfl (by decide) hB' (w := 32) (by decide) (by omega)
      (by rw [← h31']; rfl)
    have hcov : ∀ a, InLim (l13C.envAt k g st.data) (l13C.dirty ++ lim13) a ∨ HG S σ m0 hc t g a →
        InLim (l14C.envAt k (gOf σ13e (l13C.envAt k g st.data)) st'.data) l14C.dirty a ∨
          HG S σ m0 hc t (gOf σ13e (l13C.envAt k g st.data)) a := by
      intro a h
      rcases h with h | h
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) cov_1314 h)
        · exact .inr (win_hg z.gc (List.mem_cons_self ..) (o := 16 * j) (by omega) hb5
            (by decide) (by decide) h)
      · exact .inr h
    have hP : P14 C.rt S σ hc t m0 (gOf σ13e (l13C.envAt k g st.data)) st'.data :=
      ⟨j + 8, z', h31', by omega, by omega⟩
    have hm' : Match (l13C.envAt k g st.data) w13.S0 st'.data := hm
    have hpc' : st'.pc = Host.addrOf (k + l14C.i) := hpc
    exact .done _ (.inr ⟨_, hA.nextF (k0 := 18) (σ := σ13e) (p := 5) (lim := lim13) (B := l14C)
      (H' := HG S σ m0 hc t) (P' := P14 C.rt S σ hc t m0) hm' hpc' ok_w13_14 hfr
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hcov hP⟩)

/-- **The remainder loop's step**: one slot zeroed; the loop again, fewer left, or the last slot
zeroed and `calloc`'s call (`hcal`). -/
theorem edge14 (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) {R : MachineState → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) l14C (P14 C.rt S σ hc t m0) g st)
    (hcal : (g 40).toNat = 1 → ∀ st', Match (l14C.envAt k g st.data) w14.S1 st'.data →
      Stop.Ok (l14C.envAt k g st.data) k st' (.call "calloc" 78) → Eventually C.tr R st') :
    Eventually C.tr (fun st' ↦
      (∃ g', AtI k S σ m0 (hc.blocks t.slots.size) l14C (P14 C.rt S σ hc t m0) g' st' ∧
        (g' 40).toNat < (g 40).toNat) ∨ R st') st := by
  obtain ⟨j, z, h31, h1, heq⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have hb5 : (l14C.envAt k g st.data).regions[5]? = some (g 29 + BitVec.ofNat 64 (16 * j), 32) := by
    rw [← h31]; rfl
  have hm40 : ((g 40) - BitVec.ofNat 64 1).toNat = (g 40).toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (g 40).isLt
    omega
  have hcond : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 40) (.lit 1))
      (.lit 0))).eval (l14C.envAt k g st.data) = b → (b = true ↔ (g 40).toNat ≠ 1) := fun b h ↦ by
    rw [← h]
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq]
    have hv40 : (l14C.envAt k g st.data).vars 40 = g 40 := rfl
    rw [hv40]
    constructor
    · intro hne he
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [hm40]
      show _ = 0
      omega
    · intro hne he
      apply hne
      have h2 := congrArg BitVec.toNat he
      rw [hm40] at h2
      have h0 : (BitVec.ofNat 64 0).toNat = 0 := rfl
      omega
  refine At2.walkE hC.toOk hp hA (cut_in (c := l14C) hC hac z.gc.pre rfl (by decide) (by decide) hB (z.win_rw hC hb5 (by omega))) w14 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · -- One slot zeroed: the loop again.
    have hne := (hcond _ hcs.1).mp rfl
    have z' : ZI C.rt S σ hc t m0 (gOf σ14s (l14C.envAt k g st.data)) st'.data (j + 1) :=
      zi_step hA z rfl (w := 32) (fun b n h ↦ by
          rw [hb5, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.symm, h.2.symm, by omega⟩) hm w14_S0_writes (by decide) (by decide)
        w14_S0_zero (by decide) (fun _ ↦ ⟨_, _, hb5⟩) rfl rfl rfl
    have hB' := hB.keep (g' := gOf σ14s (l14C.envAt k g st.data)) rfl rfl rfl rfl rfl
    have h31' : gOf σ14s (l14C.envAt k g st.data) 31 =
        gOf σ14s (l14C.envAt k g st.data) 29 + BitVec.ofNat 64 (16 * (j + 1)) := by
      show (l14C.envAt k g st.data).base 5 + BitVec.ofInt 64 16 = _
      rw [Env.base_eq hb5, BitVec.add_assoc, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 * j + 16 = 16 * (j + 1) by omega]
      rfl
    have h40' : (gOf σ14s (l14C.envAt k g st.data) 40).toNat = (g 40).toNat - 1 := hm40
    have hfr := zi_fresh (B := l14C) z' rfl rfl (by decide) hB' (w := 32) (by decide) (by omega)
      (by rw [← h31']; rfl)
    have hcov : ∀ a, InLim (l14C.envAt k g st.data) (l14C.dirty ++ lim14) a ∨ HG S σ m0 hc t g a →
        InLim (l14C.envAt k (gOf σ14s (l14C.envAt k g st.data)) st'.data) l14C.dirty a ∨
          HG S σ m0 hc t (gOf σ14s (l14C.envAt k g st.data)) a := by
      intro a h
      rcases h with h | h
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) cov_14 h)
        · exact .inr (win_hg z.gc (List.mem_cons_self ..) (o := 16 * j) (w := 32) (by omega) hb5
            (by decide) (by decide) h)
      · exact .inr h
    have hP : P14 C.rt S σ hc t m0 (gOf σ14s (l14C.envAt k g st.data)) st'.data :=
      ⟨j + 1, z', h31', by omega, by omega⟩
    have hm' : Match (l14C.envAt k g st.data) w14.S0 st'.data := hm
    have hpc' : st'.pc = Host.addrOf (k + l14C.i) := hpc
    exact .done _ (.inl ⟨_, hA.nextF (k0 := 18) (σ := σ14s) (p := 5) (lim := lim14) (B := l14C)
      (H' := HG S σ m0 hc t) (P' := P14 C.rt S σ hc t m0) hm' hpc' ok_w14_14 hfr
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hcov hP, by omega⟩)
  · have h1' : (g 40).toNat = 1 := by
      by_contra hne
      exact absurd ((hcond _ hcs.1).mpr hne) (by decide)
    exact (hcal h1' st' hm hpc).monoR fun _ h ↦ .inr h

/-- **The zeroing**: from `28`, a stop or `calloc`'s call after the last slot (`hcal`). -/
theorem zero_run (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) {R : MachineState → Prop} (hstop : ∀ st, AllocAbort st → R st)
    (hcal : ∀ g st0, AtI k S σ m0 (hc.blocks t.slots.size) l14C (P14 C.rt S σ hc t m0) g st0 →
      (g 40).toNat = 1 → ∀ st', Match (l14C.envAt k g st0.data) w14.S1 st'.data →
      Stop.Ok (l14C.envAt k g st0.data) k st' (.call "calloc" 78) → Eventually C.tr R st')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) mC (PM C.rt S σ hc t m0) g st) :
    Eventually C.tr R st := by
  have loop14 : ∀ f g st, (g 40).toNat = f →
      AtI k S σ m0 (hc.blocks t.slots.size) l14C (P14 C.rt S σ hc t m0) g st →
      Eventually C.tr R st := by
    intro f
    induction f using Nat.strong_induction_on with
    | _ f ih =>
      intro g st hf hA
      exact Eventually.bindR (edge14 hC hac hp hA (hcal g st hA)) fun _ h ↦
        h.elim (fun ⟨g', h, hlt⟩ ↦ ih _ (hf ▸ hlt) g' _ rfl h) fun h ↦ .done _ h
  have loop13 : ∀ f g st, (g 38).toNat = f →
      AtI k S σ m0 (hc.blocks t.slots.size) l13C (P13 C.rt S σ hc t m0) g st →
      Eventually C.tr R st := by
    intro f
    induction f using Nat.strong_induction_on with
    | _ f ih =>
      intro g st hf hA
      exact Eventually.bindR (edge13 hC hac hp hA) fun _ h ↦
        h.elim (fun ⟨g', h, hlt⟩ ↦ ih _ (hf ▸ hlt) g' _ rfl h) fun ⟨g', h⟩ ↦ loop14 _ g' _ rfl h
  exact Eventually.bindR (edgeM hC hac hp hA) fun _ h ↦ h.elim (fun h ↦ .done _ (hstop _ h)) fun h ↦
    h.elim (fun ⟨g', h⟩ ↦ loop13 _ g' _ rfl h) fun ⟨g', h⟩ ↦ loop14 _ g' _ rfl h

end

end ProverX64V3Clmul.Hints.Insert
