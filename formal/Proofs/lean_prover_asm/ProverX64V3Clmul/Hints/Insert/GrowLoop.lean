module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Insert.GrowFree
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Index::insert`'s growth: the re-insertion loop (x86-64)

From `86` (`FI`) the code writes the new tags' header and the length `0` and enters the loop at
`100` (`rC`, old slot `i` in region `5`). An empty old slot is skipped; a full one is re-inserted by
`Index::insert` itself (back at `106`, `jC`), which has room in the growth and so places the key
(`room_spec`'s path, `insert_run`). After the last old slot the loop leaves for `107` (`kC`).

- `empty_edge`: from `86` to `100`, the `Index` the empty table (`Index.regrow t 0`).
- `stepR`, `stepJ`: the loop's steps; `loop_run`: the loop.
-/

namespace ProverX64V3Clmul.Hints.Insert

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

public section

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    have hm := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ hb)
    rw [Nat.pow_succ]
    omega

/-- A key's word read back. -/
theorem key_of_word (y : K) : (⟨UInt64.ofBitVec (BitVec.ofNat 64 y.lane.toNat)⟩ : K) = y := by
  obtain ⟨l⟩ := y
  congr 1
  apply UInt64.toNat_inj.mp
  show (BitVec.ofNat 64 l.toNat).toNat = l.toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

/-- A table, its head region replaced by one at the same base and no longer. -/
theorem disjoint_head {a a' : Region} {L : List Region} (h : Disjoint (a' :: L)) (hb : a.1 = a'.1)
    (hn : a.2 ≤ a'.2) : Disjoint (a :: L) := by
  obtain ⟨hnw, hpw⟩ := h
  rw [List.pairwise_cons] at hpw
  have h0 := hnw a' (List.mem_cons_self ..)
  unfold NoWrap at h0
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hpw.2⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · unfold NoWrap; rw [hb]; omega
    · exact hnw r (List.mem_cons_of_mem _ hr)
  · have := hpw.1 r hr
    unfold Apart at this ⊢
    rw [hb]
    omega

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ σc : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat} {Q : RtState → Prop}

/-- The loop's window at old slot `i`, region `5` of `rC`. -/
theorem rC_fresh {g' : Nat → BitVec 64} {d' : MachineData} {i : Nat} (hB : B5 m0 g')
    (gc : GC rt S σ hc t m0 Q (bF hc t g') d') (hi : i < t.slots.size)
    (h36 : g' 36 = hc.slots + BitVec.ofNat 64 (16 * i)) :
    Fresh2 m0 d' (OG S σ m0 hc t) rC g' 5 :=
  win_fresh rfl rfl (by decide) hB gc
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (o := 16 * i) (w := 16)
    (by decide) (by omega) (by rw [← h36]; rfl)

/-- `rC`'s aliases: the old slot at `v34 + v35`. -/
theorem rC_alias {g' : Nat → BitVec 64} {d' : MachineData} (h : g' 36 = g' 34 + g' 35) :
    ∀ q ∈ rC.aliases, q.1.eval (rC.envAt k g' d') =
      (rC.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb : (rC.envAt k g' d').base 5 = g' 36 := Env.base_eq (n := 16) rfl
  have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
  intro q hq
  simp only [rC, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (g' 34) (g' 35) = _
    rw [hb, h0, BitVec.add_zero, h]; simp only [BinOp.apply, low_W64, ext_W64]
  · show BinOp.apply .add .W64 (g' 35) (g' 34) = _
    rw [hb, h0, BitVec.add_zero, h]; simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _

/-- The loop's end test: `16 n = 16 + 16 i`, slot `i` the last. -/
theorem endc_eval {E : Env} {n i : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n)
    (h35 : E.vars 35 = BitVec.ofNat 64 (16 * i)) (hi : i < n) (hn : n < 2 ^ 58) :
    (SBool.cmp .eq .W64 (.bin .shl .W64 (.var 21) (.lit 4)) (.bin .add .W64 (.lit 16) (.var 35))).eval E =
      decide (i + 1 = n) := by
  have hsh := eval_shl4 (E := E) (X := .var 21) h21 (by omega)
  have hadd : (Sym.bin .add .W64 (.lit 16) (.var 35)).eval E = BitVec.ofNat 64 (16 * (i + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.vars 35) = _
    simp only [BinOp.apply, low_W64, ext_W64, h35]
    rw [← BitVec.ofNat_add]; congr 1; omega
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [hsh, hadd]
  by_cases h : i + 1 = n
  · subst h; simp
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- `RI` at ghosts that agree on its ones. -/
theorem RI.congr {g g' : Nat → BitVec 64} {d : MachineData} {i : Nat}
    (r : RI rt S σ hc t m0 g d i) (e21 : g' 21 = g 21) (e29 : g' 29 = g 29) (e33 : g' 33 = g 33)
    (e34 : g' 34 = g 34) (e37 : g' 37 = g 37) : RI rt S σ hc t m0 g' d i := by
  have hH : hN g' = hN g := by simp only [hN, e29, e33]
  have hQ : QF σ hc t g' = QF σ hc t g := by simp only [QF, nblk, tblk, e29, e33]
  have hb : bF hc t g' = bF hc t g := by simp only [bF, nblk, tblk, e29, e33]
  exact ⟨by rw [e21]; exact r.n, r.n58, by rw [e34]; exact r.s34, by rw [e37]; exact r.s37,
    by rw [hQ, hb]; exact r.gc, by rw [hH]; exact r.idx⟩

/-- **To the loop's next old slot** (`100`), from a leaf of `rC` or `jC` without stores. -/
theorem adv_R {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) A P g st) {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + rC.i))
    (hok : edgeOkF 18 σRs A rC 5 S' [] = true) (hcov : A.dirty.all (covered σRs [] A rC) = true)
    (hB : B5 m0 g) {i : Nat} (hi : i + 1 < t.slots.size) (h35 : g 35 = BitVec.ofNat 64 (16 * i))
    (r : RI rt S σ hc t m0 g st'.data (i + 1)) :
    AtI k S σ m0 (hc.blocks t.slots.size) rC (PR rt S σ hc t m0)
      (gOf σRs (A.envAt k g st.data)) st' ∧
      (g 35).toNat < (gOf σRs (A.envAt k g st.data) 35).toNat := by
  have hB' : B5 m0 (gOf σRs (A.envAt k g st.data)) := hB.keep rfl rfl rfl rfl rfl
  have r' : RI rt S σ hc t m0 (gOf σRs (A.envAt k g st.data)) st'.data (i + 1) :=
    r.congr rfl rfl rfl rfl rfl
  have h58 := r.n58
  have h35' : gOf σRs (A.envAt k g st.data) 35 = BitVec.ofNat 64 (16 * (i + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 35) = _
    simp only [BinOp.apply, low_W64, ext_W64, h35]
    rw [← BitVec.ofNat_add]; congr 1; omega
  have h36' : gOf σRs (A.envAt k g st.data) 36 =
      gOf σRs (A.envAt k g st.data) 34 + gOf σRs (A.envAt k g st.data) 35 := by
    show BinOp.apply .add .W64 (g 34) (r16S.eval (A.envAt k g st.data)) =
      g 34 + r16S.eval (A.envAt k g st.data)
    simp only [BinOp.apply, low_W64, ext_W64]
  have h36s : gOf σRs (A.envAt k g st.data) 36 = hc.slots + BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [h36', r'.s34, h35']
  refine ⟨hA.nextF (k0 := 18) (σ := σRs) (p := 5) (lim := []) (B := rC) (H' := HG S σ m0 hc t)
    (P' := PR rt S σ hc t m0) hm hpc hok (rC_fresh hB' r'.gc hi h36s) (rC_alias h36')
    (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov
      (by rwa [List.append_nil] at h))) .inr)
    ⟨i + 1, hi, h35', h36', r'⟩, ?_⟩
  rw [h35', h35, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **To the loop's end** (`107`), from a leaf of `rC` or `jC` without stores. -/
theorem adv_K {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) A P g st) {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + kC.i))
    (hok : edgeOkF 18 [] A kC 5 S' [] = true) (hcov : A.dirty.all (covered [] [] A kC) = true)
    (r : RI rt S σ hc t m0 g st'.data t.slots.size) :
    AtI k S σ m0 (hc.blocks t.slots.size) kC (PK rt S σ hc t m0)
      (gOf [] (A.envAt k g st.data)) st' :=
  hA.nextF (k0 := 18) (σ := []) (p := 5) (lim := []) (B := kC) (H' := HG S σ m0 hc t)
    (P' := PK rt S σ hc t m0) hm hpc hok (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov
      (by rwa [List.append_nil] at h))) .inr)
    (r.congr rfl rfl rfl rfl rfl)

/-- **From `86` to `100`**: the tags' header, the length `0`; the empty table of `2 n` slots. -/
theorem empty_edge (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) fC (FI C.rt S σ hc t m0) g st) :
    Eventually C.tr (fun st' ↦
      ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) rC (PR C.rt S σ hc t m0) g' st') st := by
  have f := hA.p
  have hB := base5_ghosts hA rfl rfl
  have hN2 := two_le_size f.gc.pre.2.2.2.1
  have h58 := f.n58
  have G := f.gc.geo
  have hIB : indexBytes = 56 := rfl
  have hv : (fC.envAt k g st.data).vars 21 = BitVec.ofNat 64 t.slots.size := f.n
  have hsh := eval_shl4 (E := fC.envAt k g st.data) (X := .var 21) hv (by omega)
  refine At2.walkE hC.toOk hp hA (cut_in (c := fC) hC hac f.gc.pre rfl (by decide) (by decide) hB (fun b n h ↦ by cases h)) wF ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · -- `16 n` is not `0`.
    exfalso
    have h := hcs.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq] at h
    rw [hsh] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have h0 : ((Sym.lit 0).eval (fC.envAt k g st.data)).toNat = 0 := rfl
    omega
  have hso := hm.sameOutside_within hA.wf wF_S0_writes
  have gc' := GC.walk hA f.gc rfl hB (w := 0) (fun b n h ↦ by cases h) hm wF_S0_writes (by decide)
  have hb1 : (fC.envAt k g st.data).regions[1]? = some (aOf m0, 56) := by rw [← hB.a]; rfl
  -- Memory kept but the `Index`'s bytes `24` to `56`.
  have hkeep : ∀ q, ¬ ((aOf m0).toNat + 24 ≤ q.toNat ∧ q.toNat < (aOf m0).toNat + 56) →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hso q fun hl ↦ by
    obtain ⟨pr, hpr, b, sz, hb, hlo, hhi⟩ := hl
    rw [show limF = [(1, 24, 56)] from rfl, List.mem_singleton] at hpr
    subst hpr
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hq ⟨hlo, hhi⟩
  have hnwN : (g 29).toNat + 32 * t.slots.size ≤ 2 ^ 64 := f.gc.blk_nw (r := nblk g t) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hnwT : (g 33).toNat + 2 * t.slots.size ≤ 2 ^ 64 := f.gc.blk_nw (r := tblk g t) (List.mem_cons_self ..)
  have hiN : Apart (aOf m0) indexBytes (g 29) (32 * t.slots.size) :=
    f.gc.idx_apart (r := nblk g t) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hiT : Apart (aOf m0) indexBytes (g 33) (2 * t.slots.size) :=
    f.gc.idx_apart (r := tblk g t) (List.mem_cons_self ..)
  unfold Apart at hiN hiT
  obtain ⟨w24, w32, w40, w48⟩ := wF_S0_hdr
  have a24 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 24) (n := 8) (by decide) w24)
  have a32 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 32) (n := 8) (by decide) w32)
  have a40 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 40) (n := 8) (by decide) w40)
  have a48 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 48) (n := 8) (by decide) w48)
  have e2 : (n2S.eval (fC.envAt k g st.data)).toNat % 256 ^ 8 = 2 * t.slots.size := by
    rw [ev_n2 hv, BitVec.toNat_ofNat]; omega
  have e33 : ((Sym.var 33).eval (fC.envAt k g st.data)).toNat % 256 ^ 8 = (g 33).toNat :=
    Nat.mod_eq_of_lt (g 33).isLt
  have e0 : ((Sym.lit 0).eval (fC.envAt k g st.data)).toNat % 256 ^ 8 = 0 := rfl
  rw [e2] at a24 a40
  rw [e33] at a32
  rw [e0] at a48
  have h2n : (BitVec.ofNat 64 (2 * t.slots.size)).toNat = 2 * t.slots.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hT : VecHdrAt st'.data.dmem (aOf m0 + 24#64) ⟨BitVec.ofNat 64 (2 * t.slots.size), g 33⟩
      (2 * t.slots.size) := by
    refine ⟨by rw [h2n]; exact a24, ?_, ?_, by rw [h2n]⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact a32
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact a40
  have hS : VecHdrAt st'.data.dmem (aOf m0) ⟨BitVec.ofNat 64 (2 * t.slots.size), g 29⟩
      (2 * t.slots.size) := VecHdrAt.of_agree f.hdr fun q hq ↦ hkeep q fun ⟨h1, _⟩ ↦ by
    rw [Runtime.inRange_iff (by have := G.a; omega)] at hq; omega
  have hz : ∀ i < 2 * t.slots.size, SlotAt st'.data.dmem (g 29 + BitVec.ofNat 64 (16 * i)) (0, 0) :=
    fun i hi ↦ SlotAt.of_agree (f.zero i hi) fun jj hjj ↦ hkeep _ fun ⟨h1, h2⟩ ↦ by
      rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)] at h1 h2
      omega
  have ht : BytesAt st'.data.dmem (g 33) (List.replicate (2 * t.slots.size) 0) :=
    BytesAt.of_agree f.tags fun i hi ↦ hkeep _ fun ⟨h1, h2⟩ ↦ by
      simp only [List.length_replicate] at hi
      rw [toNat_off (by omega)] at h1 h2
      omega
  have hidx : IndexAt st'.data.dmem (aOf m0) (hN g) (t.regrow 0) := by
    rw [regrow_zero]
    exact indexAt_empty hS hT a48 hz ht
  have hB' : B5 m0 (gOf σR0 (fC.envAt k g st.data)) := hB.keep rfl rfl rfl rfl rfl
  have r : RI C.rt S σ hc t m0 (gOf σR0 (fC.envAt k g st.data)) st'.data 0 :=
    RI.congr (g := g) ⟨f.n, f.n58, f.s34, f.s37, gc', hidx⟩ rfl rfl rfl rfl rfl
  have h36 : gOf σR0 (fC.envAt k g st.data) 36 =
      gOf σR0 (fC.envAt k g st.data) 34 + gOf σR0 (fC.envAt k g st.data) 35 :=
    (BitVec.add_zero (g 34)).symm
  have h36s : gOf σR0 (fC.envAt k g st.data) 36 = hc.slots + BitVec.ofNat 64 (16 * 0) := by
    show g 34 = _; rw [f.s34]; exact (BitVec.add_zero _).symm
  have hpc' : st'.pc = Host.addrOf (k + rC.i) := hpc
  exact .done _ ⟨_, hA.nextF (k0 := 18) (σ := σR0) (p := 5) (lim := limF) (B := rC)
    (H' := HG S σ m0 hc t) (P' := PR C.rt S σ hc t m0) hm hpc' ok_wF_R
    (rC_fresh hB' gc' (by omega) h36s) (rC_alias h36) (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) cov_FR h)) .inr)
    ⟨0, by omega, rfl, h36, r⟩⟩

/-- `RI` across a walk without stores. -/
theorem RI.keep_walk {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) A P g st) {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st'.data) (hmem : S'.mem = []) {i : Nat}
    (r : RI rt S σ hc t m0 g st.data i) (hrs : A.rs.take 5 = base5) (hB : B5 m0 g) :
    RI rt S σ hc t m0 g st'.data i := by
  have hw : writesWithin S' [] = true := by unfold writesWithin; rw [hmem]; rfl
  have hso := hm.sameOutside_within hA.wf hw
  exact ⟨r.n, r.n58, r.s34, r.s37,
    GC.walk hA r.gc hrs hB (w := 0) (fun _ _ _ q hq ↦ absurd hq (by unfold InRange; omega)) hm hw
      (by decide),
    IndexAt.of_agree r.idx fun q _ ↦ hso q (fun ⟨_, h, _⟩ ↦ by cases h)⟩

/-- `RI` past an empty old slot. -/
theorem RI.succ0 {g : Nat → BitVec 64} {d : MachineData} {i : Nat} (r : RI rt S σ hc t m0 g d i)
    (hi : i < t.slots.size) (h0 : (t.slots[i]).1 = 0) : RI rt S σ hc t m0 g d (i + 1) :=
  ⟨r.n, r.n58, r.s34, r.s37, r.gc, by rw [Index.regrow_succ t hi, ite_eq_left h0]; exact r.idx⟩

/-- **The loop after slot `i`'s re-insertion** (`106`): the next old slot or the end. -/
theorem stepJ (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) jC (PJ C.rt S σ hc t m0) g st) :
    Eventually C.tr (fun st' ↦
      (∃ g', AtI k S σ m0 (hc.blocks t.slots.size) rC (PR C.rt S σ hc t m0) g' st' ∧
        (g 35).toNat < (g' 35).toNat) ∨
      ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) kC (PK C.rt S σ hc t m0) g' st') st := by
  obtain ⟨i, hi, h35, r⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have hec := endc_eval (E := jC.envAt k g st.data) r.n h35 hi r.n58
  refine At2.walkE hC.toOk hp hA (cut_in (c := jC) hC hac r.gc.pre rfl (by decide) (by decide) hB (fun b n h ↦ by cases h)) wJ ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · have he : i + 1 = t.slots.size := by
      have := hcs.1; dsimp only at this; rw [hec] at this; exact of_decide_eq_true this
    have r' := RI.keep_walk hA hm wJ_S0_mem r rfl hB
    exact .done _ (.inr ⟨_, adv_K hA hm hpc ok_wJ_K cov_JK (he ▸ r')⟩)
  · have he : i + 1 ≠ t.slots.size := by
      have := hcs.1; dsimp only at this; rw [hec] at this; exact of_decide_eq_false this
    have r' := RI.keep_walk hA hm wJ_S0_mem r rfl hB
    exact .done _ (.inl ⟨_, adv_R hA hm hpc ok_wJ_R cov_JR hB (by omega) h35 r'⟩)

/-- **The loop at old slot `i`** (`100`): an empty slot skipped (the next or the end), or the key
re-inserted by `Index::insert` (back at `106`), or a stop. -/
theorem stepR (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hS : insertFrame ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) rC (PR C.rt S σ hc t m0) g st) :
    Eventually C.tr (fun st' ↦ AllocAbort st' ∨
      (∃ g', AtI k S σ m0 (hc.blocks t.slots.size) rC (PR C.rt S σ hc t m0) g' st' ∧
        (g 35).toNat < (g' 35).toNat) ∨
      (∃ g', AtI k S σ m0 (hc.blocks t.slots.size) jC (PJ C.rt S σ hc t m0) g' st' ∧
        g' 35 = g 35) ∨
      ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) kC (PK C.rt S σ hc t m0) g' st') st := by
  obtain ⟨i, hi, h35, h36, r⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have h58 := r.n58
  have hwf := r.gc.pre.2.2.2.1
  have hN2 := two_le_size hwf
  have G := r.gc.geo
  have hIF : insertFrame = 80 := rfl
  have hIB : indexBytes = 56 := rfl
  have hec := endc_eval (E := rC.envAt k g st.data) r.n h35 hi h58
  have hb5 : (rC.envAt k g st.data).regions[5]? = some (hc.slots + BitVec.ofNat 64 (16 * i), 16) := by
    rw [show hc.slots + BitVec.ofNat 64 (16 * i) = g 36 by rw [h36, r.s34, h35]]; rfl
  have hbase : (rC.envAt k g st.data).base 5 = hc.slots + BitVec.ofNat 64 (16 * i) :=
    Env.base_eq hb5
  have hsl := r.gc.oldS i hi
  have hkey : (rC.envAt k g st.data).load 5 0 8 = BitVec.ofNat 64 (t.slots[i]).1.lane.toNat :=
    load_of_wordAt (by
      rw [hbase, show ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b from fun b ↦ BitVec.add_zero b]
      exact hsl.1)
  have hexp : (rC.envAt k g st.data).load 5 8 4 = BitVec.ofNat 64 (t.slots[i]).2 :=
    load_of_wordAt (by rw [hbase]; exact hsl.2)
  have hkc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 5 0 8) (.load 5 0 8)) (.lit 0)).eval
      (rC.envAt k g st.data) = decide ((t.slots[i]).1 = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    show (BinOp.apply .and .W64 ((rC.envAt k g st.data).load 5 0 8)
      ((rC.envAt k g st.data).load 5 0 8) == BitVec.ofNat 64 0) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, hkey]
    by_cases h0 : (t.slots[i]).1 = 0
    · rw [decide_eq_true h0, beq_iff_eq]; exact (key_word_eq_zero _).mpr h0
    · rw [decide_eq_false h0, beq_eq_false_iff_ne]; exact fun h ↦ h0 ((key_word_eq_zero _).mp h)
  refine At2.walkE hC.toOk hp hA (cut_in (c := rC) hC hac r.gc.pre rfl (by decide) (by decide) hB fun b n hb j hj ↦ by
      have hb' := hb5.symm.trans hb
      rw [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact r.gc.blk_rw hC (inRegions_of_win (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) G.sl
        (o := 16 * i) (w := 16) (by omega) (inRange_off0 hj))) wR ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_,
      trivial⟩
  · -- An empty last slot: the end.
    have he : i + 1 = t.slots.size := by
      have := hcs.1; dsimp only at this; rw [hec] at this; exact of_decide_eq_true this
    have h0 : (t.slots[i]).1 = 0 := by
      have := hcs.2.1; dsimp only at this; rw [hkc] at this; exact of_decide_eq_true this
    have r' := (RI.keep_walk hA hm wR_S0_mem r rfl hB).succ0 hi h0
    exact .done _ (.inr (.inr (.inr ⟨_, adv_K hA hm hpc ok_wR_K cov_RK (he ▸ r')⟩)))
  · -- An empty slot: the next.
    have he : i + 1 ≠ t.slots.size := by
      have := hcs.1; dsimp only at this; rw [hec] at this; exact of_decide_eq_false this
    have h0 : (t.slots[i]).1 = 0 := by
      have := hcs.2.1; dsimp only at this; rw [hkc] at this; exact of_decide_eq_true this
    have r' := (RI.keep_walk hA hm wR_S0_mem r rfl hB).succ0 hi h0
    exact .done _ (.inr (.inl ⟨_, adv_R hA hm hpc ok_wR_R cov_RR hB (by omega) h35 r'⟩))
  -- A full slot: `Index::insert` on its key.
  have hx0 : (t.slots[i]).1 ≠ 0 := by
    have := hcs.1; dsimp only at this; rw [hkc] at this; exact of_decide_eq_false this
  have hr0 : (rC.envAt k g st.data).regions[0]? = some (rspOf m0 - 80#64, 88) := by
    rw [← hB.f]; rfl
  have hb1 : (rC.envAt k g st.data).regions[1]? = some (aOf m0, 56) := by rw [← hB.a]; rfl
  have hso := hm.sameOutside_within hA.wf wR_S1_writes
  have gc1 := GC.walk hA r.gc rfl hB (w := 0)
    (fun _ _ _ q hq ↦ absurd hq (by unfold InRange; omega)) hm wR_S1_writes (by decide)
  obtain ⟨σc, ha⟩ := gc1.at
  have hr1 : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 insertFrame := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ wR_S1_rsp]
    show (rC.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨a1, a2, a3⟩ := wR_S1_args
  have hrdi : reg st'.data .rdi = aOf m0 := by
    show st'.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ a1]
    show (rC.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrsi : reg st'.data .rsi = BitVec.ofNat 64 (t.slots[i]).1.lane.toNat := by
    show st'.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ a2]; exact hkey
  have hrdx : reg st'.data .rdx = BitVec.ofNat 64 (t.slots[i]).2 := by
    show st'.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ a3]; exact hexp
  have he32 : (t.slots[i]).2 < 2 ^ 32 := by
    have := wordOf_lt st.data.dmem (hc.slots + BitVec.ofNat 64 (16 * i) + 8#64) 4
    rw [hsl.2.2] at this
    omega
  have hkk : ((BitVec.ofNat 64 (t.slots[i]).2).setWidth 32).toNat = (t.slots[i]).2 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show (t.slots[i]).2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt he32]
  -- The growth so far: room for the key, which it does not hold.
  obtain ⟨hwfi, hszi, hleni, hmemi⟩ := Index.WF.regrow hwf i
  have hlenT : ((t.slots.toList.take i).filter fun e ↦ e.1 != 0).length ≤ t.len := by
    have hs : ((t.slots.toList.take i).filter fun e : K × Nat ↦ e.1 != 0).Sublist
        (t.slots.toList.filter fun e ↦ e.1 != 0) := (List.take_sublist _ _).filter _
    have h2 : (t.slots.toList.filter fun e : K × Nat ↦ e.1 != 0).length = t.len := by
      rw [← List.countP_eq_length_filter, Array.countP_toList, hwf.len]
    exact h2 ▸ hs.length_le
  have hroom : 2 * ((t.regrow i).len + 1) ≤ (t.regrow i).slots.size := by
    rw [hszi, hleni]; have := hwf.load; omega
  have hnot : ∀ j, ¬ (t.regrow i).Mem (t.slots[i]).1 j := by
    intro j hj
    obtain ⟨-, hin⟩ := (hmemi _ _).mp hj
    obtain ⟨i', he⟩ := List.mem_iff_getElem?.mp hin
    rw [List.getElem?_take] at he
    by_cases hlt : i' < i
    · rw [ite_eq_left hlt, Array.getElem?_toList] at he
      have h2 : t.slots[i]? = some ((t.slots[i]).1, (t.slots[i]).2) := by
        rw [Array.getElem?_eq_getElem hi]
      exact absurd (hwf.inj i' i _ _ _ he h2 hx0) (by omega)
    · rw [ite_eq_right hlt] at he; cases he
  have hsz2 : ∀ x kk, ((t.regrow i).insert x kk).slots.size = 2 * t.slots.size := fun x kk ↦ by
    rw [Index.insert_of_room hroom, place_size, hszi]
  have hSS : S - insertFrame + insertFrame = S := by omega
  -- The blocks of the growth, among the tracked ones.
  have hsubNT : ∀ x ∈ [nblk g t, tblk g t], x ∈ bF hc t g := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_self ..
  have hmS : (hc.slots, 16 * t.slots.size) ∈ bF hc t g :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hnwN : (g 29).toNat + 32 * t.slots.size ≤ 2 ^ 64 := gc1.blk_nw (r := nblk g t) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hnwT : (g 33).toNat + 2 * t.slots.size ≤ 2 ^ 64 := gc1.blk_nw (r := tblk g t) (List.mem_cons_self ..)
  have hNS : Apart (g 29) (32 * t.slots.size) hc.slots (16 * t.slots.size) :=
    gc1.blk_apart (r := nblk g t) (r' := (hc.slots, 16 * t.slots.size))
      (.cons _ (.cons_cons _ (.cons_cons _ .slnil)))
  have hTS : Apart (g 33) (2 * t.slots.size) hc.slots (16 * t.slots.size) :=
    gc1.blk_apart (r := tblk g t) (r' := (hc.slots, 16 * t.slots.size))
      (.cons_cons _ (.cons _ (.cons_cons _ .slnil)))
  -- A byte of the old slots is in no new block.
  have hSnew : ∀ q, InRange hc.slots (16 * t.slots.size) q → ¬ InRegions [nblk g t, tblk g t] q := by
    rintro q hq ⟨x, hx, hqx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact not_in_of_apart (show Apart hc.slots (16 * t.slots.size) (g 29) (32 * t.slots.size) by
        unfold Apart at hNS ⊢; omega) G.sl hnwN hq hqx
    · exact not_in_of_apart (show Apart hc.slots (16 * t.slots.size) (g 33) (2 * t.slots.size) by
        unfold Apart at hTS ⊢; omega) G.sl hnwT hq hqx
  -- The callee's precondition.
  have hbp : BasePre C.rt (S - insertFrame) σc (hN g) (t.regrow i) st'.data := by
    refine ⟨by rw [hSS]; exact gc_pre gc1 ha hr1, (by call_rule hm.df.trans r.gc.df), ?_, hwfi, ?_,
      by show (⟨UInt64.ofBitVec (reg st'.data .rsi)⟩ : K) ≠ 0; rw [hrsi, key_of_word]; exact hx0,
      by show ∀ j, ¬ (t.regrow i).Mem ⟨UInt64.ofBitVec (reg st'.data .rsi)⟩ j
         rw [hrsi, key_of_word]; exact hnot⟩
    · show IndexAt _ (reg st'.data .rdi) _ _
      rw [hrdi]
      refine IndexAt.of_agree r.idx fun q hq ↦ walk0_keep r.gc hr0 hso ?_
      rw [hszi, hN_blocks] at hq
      exact hq.elim .inl fun ⟨x, hx, h⟩ ↦ .inr ⟨x, hsubNT x hx, h⟩
    · show HeapOk σc st'.data (S - insertFrame + insertFrame) (reg st'.data .rdi, indexBytes) _
      rw [hSS, hrdi, hszi, hN_blocks]
      refine ⟨fun b hb ↦ ha.live b (hsubNT b hb), ha.map, ?_, ha.no,
        gc1.pre.2.2.2.2.1.2.2.2.2⟩
      refine disjoint_head (a' := stackRegion m0 (S + insertFrame))
        (disjoint_perm (.cons _ (.cons _ (.swap _ _ _)))
          (disjoint_sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
            (List.nil_sublist _))))) gc1.apart)) ?_ ?_
      · show rspOf st'.data - BitVec.ofNat 64 S = rspOf m0 - BitVec.ofNat 64 (S + insertFrame)
        rw [hr1, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
      · show S + 8 ≤ S + insertFrame + 8
        omega
  have hlab : Kraken.Labels.label!
      "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB2_5Index6insert" =
      Host.addrOf k := entry_addr hp
  have hac' : InsIn C (S - insertFrame) st'.data := ⟨by
    rw [hSS]; exact hac.stk.below hr1 (Nat.le_refl _) gc1.pre.1.1.1 gc1.pre.1.1.2.1, fun q hq ↦ hac.idx q (hrdi ▸ hq)⟩
  refine Eventually.monoR (At2.callRS (Stp := AllocAbort) hA hm hpc
    (Pc := fun m ↦ (InsIn C (S - insertFrame) m ∧ BasePre C.rt (S - insertFrame) σc (hN g) (t.regrow i) m) ∧
      2 * ((t.regrow i).len + 1) ≤ (t.regrow i).slots.size)
    (Qc := InsertPost C.rt (S - insertFrame) σc (hN g) (t.regrow i))
    (fun m ⟨⟨hac, hb⟩, hr⟩ ↦ by
      rw [hlab]
      exact insert_run hC hac hp hb (fun hg _ ↦ absurd hr (by omega)) fun hg _ ↦ absurd hr (by omega))
    ⟨⟨hac', hbp⟩, hroom⟩ rfl (σ := []) (res := []) (resM := []) (p := 5) (lim := lim0) (clim := climI)
    (cp := []) (H' := HG S σ m0 hc t) (P' := PJ C.rt S σ hc t m0)
    (Rc := fun a ↦ σc.own a ∨ scratch st'.data S a ∨ InRegions [nblk g t, tblk g t] a ∨
      (st'.data.dmem.get? a).isNone)
    ok_wR_J fun st2 hq ↦ ?_) fun _ h ↦ h.elim (fun h ↦ .inr (.inr (.inl ⟨_, h, rfl⟩))) .inl
  obtain ⟨hdf2, σ', h'', hpost, hno', hidx', hsw, hor, -, hhkI⟩ := hq
  have hh : h'' = hN g := hor.resolve_left (by omega)
  subst hh
  rw [hSS, hrdi, hszi, hN_blocks] at hpost
  rw [hrdi] at hno'
  rw [hrdi, hrsi, key_of_word, hrdx, hkk] at hidx'
  rw [hszi, hsz2, hN_blocks] at hsw
  have hidx2 : IndexAt st2.data.dmem (aOf m0) (hN g) (t.regrow (i + 1)) := by
    rw [Index.regrow_succ t hi, ite_eq_right hx0, ← Index.insert_of_room hroom]; exact hidx'
  refine ⟨gc_effX (c := rC) (Gx := InRange (aOf m0) indexBytes)
      (Gc := InRegions [nblk g t, tblk g t]) rfl (by decide) hB (fun b n hb j hj ↦ ?_) gc1 ha hr1
      hpost (fun a h ↦ ⟨h, ?_⟩) (fun a h ↦ ?_) (fun a h ↦ ?_) (fun r b n hb j hj h ↦ ?_),
    (fun c hcp ↦ by cases hcp), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq), fun a h ↦ ?_, ⟨i, hi, h35, r.n, r.n58, r.s34, r.s37, ?_, hidx2⟩⟩
  · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact inRegions_of_win hmS G.sl (o := 16 * i) (w := 16) (by omega) (inRange_off0 hj)
  · obtain ⟨x, hx, hq⟩ := h
    rcases gc1.src a ⟨x, hsubNT x hx, hq⟩ with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  · rw [Runtime.inRange_iff G.a] at h
    exact ⟨(1, 0, 56), List.mem_singleton_self _, aOf m0, 56, hb1, by dsimp only; omega,
      by dsimp only; omega⟩
  · obtain ⟨x, hx, hq⟩ := h
    rcases gc1.src a ⟨x, hsubNT x hx, hq⟩ with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr (.inr h))
  · by_cases hr5 : r < 5
    · obtain ⟨x, hx, hq⟩ := h
      exact gc_gap (c := rC) rfl hB gc1 ha hr5 hb hj ⟨x, hsubNT x hx, hq⟩
    · have : r < 6 := regions_lt (B := rC.toCut) hb
      obtain rfl : r = 5 := by omega
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine hSnew _ ?_ h
      have hq : InRange hc.slots (16 * t.slots.size)
          (hc.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) := inRange_off (by omega)
      exact hq
  · rcases h with h | h
    · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) cov_RJ h)
    · exact .inr (.inl h)
  · -- The growth's context after the call.
    refine gc_after (hh := hhkI) gc1 ha hr1 hpost (fun _ h ↦ .inr h) hdf2 (fun p h ↦ ?_) (fun b ↦ ?_)
      (gc_live_after ha hpost (fun x hx ↦ hx) fun x hx ↦ ?_) hno'
      (gc_map_after ha hpost fun q hq ⟨x, hx, hqx⟩ ↦
        not_in_of_apart (gc1.idx_apart (hsubNT x hx)) G.a (gc1.blk_nw (hsubNT x hx)) hq hqx) gc1.src gc1.apart hmS
      (fun q hq h ↦ h.elim (fun h ↦ ?_) (hSnew q hq))
    · rcases h with h | ⟨x, hx, hq⟩
      · exact .inr (.inr (.inl h))
      · rcases gc1.src p ⟨x, hsubNT x hx, hq⟩ with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr h))
    · rw [hsw b, ha.q b]
      tauto
    · rw [hsw x]
      by_cases hxL : x ∈ [nblk g t, tblk g t]
      · exact .inr hxL
      · exact .inl ⟨(ha.live x hx).1, hxL⟩
    · have hSI : Apart hc.slots (16 * t.slots.size) (aOf m0) indexBytes := by
        unfold Apart; have := G.a_sl; omega
      exact not_in_of_apart hSI G.sl G.a hq h

/-- **The re-insertion loop**: from `100`, a stop or `107`. -/
theorem loop_run (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hS : insertFrame ≤ S) {R : MachineState → Prop}
    (hstop : ∀ st, AllocAbort st → R st)
    (hk : ∀ g st, AtI k S σ m0 (hc.blocks t.slots.size) kC (PK C.rt S σ hc t m0) g st →
      Eventually C.tr R st) :
    ∀ g st, AtI k S σ m0 (hc.blocks t.slots.size) rC (PR C.rt S σ hc t m0) g st →
      Eventually C.tr R st := by
  suffices h : ∀ f g st, 2 ^ 64 - (g 35).toNat = f →
      AtI k S σ m0 (hc.blocks t.slots.size) rC (PR C.rt S σ hc t m0) g st →
      Eventually C.tr R st from fun g st hA ↦ h _ g st rfl hA
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro g st hf hA
    refine Eventually.bindR (stepR hC hac hp hS hA) fun st' h ↦ ?_
    rcases h with h | ⟨g', h, hlt⟩ | ⟨g', h, he⟩ | ⟨g', h⟩
    · exact .done _ (hstop _ h)
    · exact ih _ (by have := (g' 35).isLt; omega) g' st' rfl h
    · exact Eventually.bindR (stepJ hC hac hp h) fun st'' h' ↦ h'.elim
        (fun ⟨g'', h'', hlt''⟩ ↦ ih _ (by rw [he] at hlt''; have := (g'' 35).isLt; omega) g''
          st'' rfl h'')
        fun ⟨g'', h''⟩ ↦ hk g'' st'' h''
    · exact hk g' st' h

end

end ProverX64V3Clmul.Hints.Insert
