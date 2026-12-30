module

public import ProverX64V3Clmul.Execute.SegRun.Args.HeadStep

/-!
# `Prediction::args` (x86-64): the entry's cut

- `entry_at`: the entry's cut holds at the entry (`Pe0`);
- `base_ent`: the ghosts the entry's walk reads from the prediction: the arguments' pointer and count, `start(k).fp`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionArgs (code)

@[expose] public section

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] (c : Call) : Nat → BitVec 64 := entryG c.m0 frameSize labs

end

public section

variable {c : Call}

section
variable [Kraken.Labels]

theorem entry_regions (c : Call) : entry.regions (gE c) = baseList c := rfl

theorem baseG_entry (c : Call) : BaseG c (gE c) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [Kraken.Labels] in
/-- The bytes of a word. -/
theorem word_bytes {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) {x : BitVec 64} (hx : x.toNat = v) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := fun i hi => by
  rw [h.byte hi, Sym.byteOf, hx, Nat.pow_mul]

omit [Kraken.Labels] in
/-- The bytes of half of a constant pool. -/
theorem list_bytes {d : DataMem} {a : BitVec 64} {l : List UInt8} (h : BytesAt d a l) {o : Nat} {x : BitVec 64}
    (hl : ∀ i < 8, l[o + i]? = some (Sym.byteOf x i)) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i) :=
  fun i hi => by
    obtain ⟨hlt, h1⟩ := List.getElem?_eq_some_iff.mp (hl i hi)
    rw [h _ hlt, h1]

variable (he : Entry c)
include he

/-- **The words of the empty table and the constant pools.** -/
theorem lab_words {E : Env} (hE : E.regions = baseList c) : ∀ w ∈ labWords, ∀ i < w.n,
    c.m0.dmem.get? (E.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval E) i) := by
  have hb : ∀ r < 7, ∀ q, (baseList c)[r]? = some q → E.base r = q.1 := fun r hr q hq =>
    Env.base_eq (n := q.2) (by rw [hE]; exact hq)
  have b3 := hb 3 (by decide) _ rfl
  have b4 := hb 4 (by decide) _ rfl
  have b5 := hb 5 (by decide) _ rfl
  have b6 := hb 6 (by decide) _ rfl
  have c1 := (he.consts argsConsts[1] (List.getElem_mem ..)).2.1
  have c2 := (he.consts argsConsts[2] (List.getElem_mem ..)).2.1
  have c3 := (he.consts argsConsts[3] (List.getElem_mem ..)).2.1
  obtain ⟨t0, t1⟩ := he.tableWords
  intro w hw i hi
  simp only [labWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [b3, Nat.zero_add]
    exact word_bytes t0 rfl i hi
  · rw [b3, ← addr_add]
    exact word_bytes (t1 0 (by decide)) (x := BitVec.ofNat 64 0) rfl i hi
  · rw [b3, ← addr_add]
    exact word_bytes (t1 1 (by decide)) (x := BitVec.ofNat 64 0) rfl i hi
  · rw [b3, ← addr_add]
    exact word_bytes (t1 2 (by decide)) (x := BitVec.ofNat 64 0) rfl i hi
  · rw [b4]
    exact list_bytes c1 (o := 0) (x := BitVec.ofNat 64 mulLookupLo) (by decide) i hi
  · rw [b4]
    exact list_bytes c1 (o := 8) (x := BitVec.ofNat 64 mulLookupHi) (by decide) i hi
  · rw [b5]
    exact list_bytes c2 (o := 0) (x := BitVec.ofNat 64 lanesLookupLo) (by decide) i hi
  · rw [b5]
    exact list_bytes c2 (o := 8) (x := BitVec.ofNat 64 lanesLookupHi) (by decide) i hi
  · rw [b6]
    exact list_bytes c3 (o := 0) (x := BitVec.ofNat 64 0) (by decide) i hi
  · rw [b6]
    exact list_bytes c3 (o := 8) (x := BitVec.ofNat 64 18446744073709551615) (by decide) i hi

/-- **The base regions**: the frame and the result are apart from the others. -/
theorem base_apart : ∀ r r' b b' n n', r ∉ baseRo → r ≠ r' → (baseList c)[r]? = some (b, n) →
    (baseList c)[r']? = some (b', n') → Apart b n b' n' := by
  intro r r' b b' n n' hro hne hr hr'
  have fo := he.out_frame
  have fp := he.area_frame he.predArea (by decide)
  have ft := he.area_frame he.table (by decide)
  have f1 := he.area_frame (he.consts argsConsts[1] (List.getElem_mem ..)).1 (by decide)
  have f2 := he.area_frame (he.consts argsConsts[2] (List.getElem_mem ..)).1 (by decide)
  have f3 := he.area_frame (he.consts argsConsts[3] (List.getElem_mem ..)).1 (by decide)
  have o1 := (he.consts argsConsts[1] (List.getElem_mem ..)).2.2.2
  have o2 := (he.consts argsConsts[2] (List.getElem_mem ..)).2.2.2
  have o3 := (he.consts argsConsts[3] (List.getElem_mem ..)).2.2.2
  match r, r', hr, hr' with
  | 0, 0, _, _ => exact absurd rfl hne
  | 0, 1, hr, hr' => cases hr; cases hr'; exact fo
  | 0, 2, hr, hr' => cases hr; cases hr'; exact fp
  | 0, 3, hr, hr' => cases hr; cases hr'; exact ft
  | 0, 4, hr, hr' => cases hr; cases hr'; exact f1
  | 0, 5, hr, hr' => cases hr; cases hr'; exact f2
  | 0, 6, hr, hr' => cases hr; cases hr'; exact f3
  | 1, 0, hr, hr' => cases hr; cases hr'; exact fo.symm
  | 1, 1, _, _ => exact absurd rfl hne
  | 1, 2, hr, hr' => cases hr; cases hr'; exact he.outPred
  | 1, 3, hr, hr' => cases hr; cases hr'; exact he.outTable
  | 1, 4, hr, hr' => cases hr; cases hr'; exact o1
  | 1, 5, hr, hr' => cases hr; cases hr'; exact o2
  | 1, 6, hr, hr' => cases hr; cases hr'; exact o3
  | 2, _, _, _ => exact absurd (by decide) hro
  | 3, _, _, _ => exact absurd (by decide) hro
  | 4, _, _, _ => exact absurd (by decide) hro
  | 5, _, _, _ => exact absurd (by decide) hro
  | 6, _, _, _ => exact absurd (by decide) hro
  | r + 7, _, hr, _ => exact absurd hr (by simp [baseList])
  | 0, r + 7, _, hr => exact absurd hr (by simp [baseList])
  | 1, r + 7, _, hr => exact absurd hr (by simp [baseList])

theorem base_all : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (baseList c)[r]? = some (b, n) →
    Clean c b n := fun r b n hr => by
  have h1 := (List.getElem?_eq_some_iff.mp hr).1
  exact (baseList_clean he r (by rw [baseList_len] at h1; exact h1) b n hr).1

omit [Kraken.Labels] he in
/-- `start(k).fp` in `u32` arithmetic. -/
theorem fp_arith {f s x : Nat} : (f % 2 ^ 32 + (s % 2 ^ 32 * (x % 2 ^ 32)) % 2 ^ 32 % 2 ^ 32) % 2 ^ 32 =
    (f + x * s) % 2 ^ 32 := by
  rw [Nat.mod_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod f, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_comm]

/-- **The prediction's words**: the arguments' pointer and count, `start(k).fp`. -/
theorem base_ent {E : Env} (hb : E.base 2 = c.pr) (hm : E.mem0 = c.m0.dmem)
    (h3 : E.vars Reg64.rdx.idx = reg c.m0 .rdx) :
    E.load 2 64 8 = c.ha.ptr ∧ E.load 2 72 8 = BitVec.ofNat 64 c.nArgs ∧
      fpS.eval E = BitVec.ofNat 64 (fp32 c.p c.kk) := by
  have w : ∀ {o n : Nat} {a : BitVec 64} {v : Nat}, a = c.pr + BitVec.ofNat 64 o → WordAt c.m0.dmem a n v →
      E.load 2 o n = BitVec.ofNat 64 v := fun ha h => by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, hm, ← ha, h.2]
  have hv := he.args.hdr
  have hp := w (o := 64) (by rw [BitVec.add_assoc]; rfl) hv.2.1
  have hl := w (o := 72) (by rw [BitVec.add_assoc]; rfl) hv.2.2.1
  have hf := w (o := 24) rfl he.pred.fp
  have hs := w (o := 88) rfl he.pred.stride
  have hk := eval_k2 h3 he.k2
  refine ⟨by rw [hp, BitVec.ofNat_toNat, BitVec.setWidth_eq], hl, ?_⟩
  show BinOp.apply .add .W32 (E.load 2 24 4) (BinOp.apply .mul .W32 (E.load 2 88 4) (k2S.eval E)) = _
  rw [hf, hs, hk]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, toNat_low, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Width.bits, fp32]
  have mm : ∀ y : Nat, y % 2 ^ 64 % 2 ^ 32 = y % 2 ^ 32 := fun y => Nat.mod_mod_of_dvd y ⟨2 ^ 32, rfl⟩
  rw [mm, mm, mm, fp_arith]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm

end

/-- **The entry's cut holds at the entry.** -/
theorem entry_at [Host] {k : Nat} (he : Entry c) :
    AtC k c (heap c 0) entry (Pe0 c) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  have hcl : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.regions (gE c))[r]? = some (b, n) → Clean c b n :=
    fun r b n hr => by
      rw [entry_regions] at hr
      exact base_all he r b n hr
  change At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe0 c) (gE c) ⟨c.m0, Host.addrOf k⟩ c.fr.rel
  refine (At2.entry2b (k := k) (P := Pe0 c) (m0 := c.m0) (fsz := frameSize) (rest := [(Reg64.rdi.idx, 32), (Reg64.rsi.idx, 96)])
    (labs := labs) (lw := labWords) (ret := 46) (ro := baseRo) (bd := baseBounds)
    ⟨fun r b n hr => (hcl r b n (by exact hr)).1, fun r b n hr => (hcl r b n (by exact hr)).2.1,
      fun r r' b b' n n' hro hne hr hr' => ?_⟩
    (lab_words he (entry_regions c)) (fun r b n hr i hi => (hcl r b n (by exact hr)).2.2 i hi)
    (align_ok he (n := frameSize + 8) rfl rfl rfl rfl) rfl).toRel
  change (entry.regions (gE c))[r]? = _ at hr
  change (entry.regions (gE c))[r']? = _ at hr'
  rw [entry_regions] at hr hr'
  exact base_apart he r r' b b' n n' hro hne hr hr'

end

end ProverX64V3Clmul.Execute.SegRun.Args
