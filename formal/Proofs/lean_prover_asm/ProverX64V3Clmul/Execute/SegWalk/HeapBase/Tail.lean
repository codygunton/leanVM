module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Ret
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Calls
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Find.Confined
public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# `heap_base::<Segment>` (x86-64): `GPow::find` and the cache's insert

From `.LBB538_41` (`193`), the key `p` missing from the shared index and the segment's cache
(`AtFind`): `GPow::find(gpow, p, MAX_CELLS)` (`find_seg`, back at `197`). `None` writes
`NotAGPower` and returns (`heapBase_find_none`); `Some e` inserts `(p, e)` into the cache
(`cacheInsert_seg`, back at `204`), then writes `Ok e` and returns (`heapBase_find_some`). Also
the return of `NotInK` from `.LBB538_22` (`99`, `notK_ret`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in call_in)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment2 (code)
open LeanVM.Parameters
open ProverAsm.Model.Execute (inK maxCells)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)

@[expose] public section

/-- **At the call of `GPow::find`** (`193`): a body state of `observe`'s machine, the word in `K`
(`p`, its lane in R13), RDI the `GPow`, `p` in neither the shared index nor the cache. -/
structure AtFind [Host] (c : Ctx) (p : K) (st : MachineData) : Prop where
  body : ∃ σ1 h1 tb1, Body c σ1 h1 (obsS c.s c.cell) tb1 st
  k : inK (obsW c.s c.cell) = .ok p
  r13 : reg st .r13 = p.lane.toBitVec
  rdi : reg st .rdi = c.ga
  look : SharedGPowTable.lookup (obsS c.s c.cell).mem.g p = none
  cache : (obsS c.s c.cell).seg.cache p = none

end

public section

variable [Host] {k : Nat} {c : Ctx}

omit [Host] in
theorem k_eta (p : K) : (⟨UInt64.ofBitVec p.lane.toBitVec⟩ : K) = p := by
  cases p; rfl

/-- **`Body0`'s state matches `insS`** (R12 aside). -/
theorem Body0.match_ins (P : c.Pre) {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
    {tb1 : Option GPowHdr} {st : MachineData} (B : Body0 c σ1 h1 s1 tb1 st) (rt0 : BitVec 64) :
    Match (henv c.F c.sa c.out st [] [] (fun _ ↦ 0) rt0) insS st ∧
      (henv c.F c.sa c.out st [] [] (fun _ ↦ 0) rt0).WFRo :=
  ⟨match_ofMachine_ro (m := st) (regions := (c.F, frameBytes) :: (c.sa, 272) :: (c.out, 72) :: [])
      (vars := fun _ ↦ 0) (ret := rt0) (ro := []) (sregions := [frameBytes, 272, 72])
      (known := [(.rsp, .ptr 0 8), (.r14, .ptr 2 0)]) (labels := []) (bounds := []) (aliases := [])
      (by simp [RegionsOk])
      ⟨henv_rsp (B.rspF P), henv_ptr henv_base2 B.out, trivial⟩ trivial trivial trivial,
    henv_wf (B.base P) (fun _ h ↦ by cases h) fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

omit [Host] in
/-- A 32-bit value below `2^32`, truncated, is itself. -/
theorem trunc32_ofNat {e : Nat} (he : e < 2 ^ 32) {x : BitVec 64}
    (hx : x.setWidth 32 = BitVec.ofNat 32 e) :
    UnOp.apply .trunc .W32 x = BitVec.ofNat 64 e := by
  show (x.setWidth 32).setWidth 64 = _
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- `OptU32`'s flag, as the code tests it (`cmpl $1, %eax`). -/
theorem eq1_flag {x : BitVec 64} {b : Bool} (h : x.setWidth 32 = if b then 1 else 0) :
    CmpOp.apply .eq .W32 x (BitVec.ofNat 64 1) = b := by
  simp only [CmpOp.apply, low, Width.bits, h]
  cases b <;> decide

omit [Host] in
/-- A 32-bit unsigned comparison of values below `2^32`. -/
theorem ult32_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

omit [Host] in
/-- A 32-bit equality of values below `2^32`. -/
theorem eq32_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low, Width.bits]
  have e : ∀ x, x < 2 ^ 32 → (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := fun x hx ↦ by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [e a ha, e b hb]
  by_cases hab : a = b
  · subst hab; simp
  · have : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := fun h ↦ hab (by
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega)
    simp [this, hab]

omit [Host] in
theorem setWidth32_ofNat (e : Nat) :
    (BitVec.ofNat 64 e).setWidth 32 = BitVec.ofNat 32 e := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The return after `NotInK`** (`99`): from a body state of `observe`'s machine, the word
outside `K`. -/
theorem notK_ret (hp : Placed code k) (P : c.Pre) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {st : MachineState}
    (B : Body c σ1 h1 (obsS c.s c.cell) tb1 st.data) {f : ProverAsm.Model.Execute.Fault}
    (hk : inK (obsW c.s c.cell) = .error f) (hpc : st.pc = Host.addrOf (k + 99)) :
    Eventually c.E.tr (Goal c) st := by
  obtain ⟨hm, hwf⟩ := B.match_plain P 0
  obtain ⟨hok, hw⟩ := wNotK_leaf
  refine walk_in P.acc.ok hp wNotK hwf (henv_in0 (B.base P)) ⟨trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  have ht := tag_written hm' henv_out (by decide) hw
  obtain ⟨h1, h2, h3⟩ := B.ret P hwf hm' hpc' hok (ret := fun _ m' ↦
    ∃ t, WordAt m'.dmem c.out 4 t ∧ (t = 2 ∨ t = 3)) fun _ ↦ ⟨2, ht, .inl rfl⟩
  refine .done _ (.inl ⟨h1, h2, ?_⟩)
  rw [heapBase_notK hk]
  exact ⟨_, (observe_rows c.s c.cell).1, (observe_rows c.s c.cell).2.2, h3⟩

/-- **From the call of `GPow::find`** (`193`) to the return: `None`, or `Some e` noted in the
cache. -/
theorem find_tail (hp : Placed code k) (P : c.Pre) (hF : FindE c.E c.rt c.T) (hI : CacheInsertE c.E c.rt c.T) {p : K} {st : MachineState}
    (A : AtFind c p st.data) (hpc : st.pc = Host.addrOf (k + 193)) :
    Eventually c.E.tr (Goal c) st := by
  obtain ⟨⟨σ1, h1, tb1, B⟩, hkp, hr13, hrdi, hlook, hcache⟩ := A
  set s1 := obsS c.s c.cell with hs1
  obtain ⟨hm, hwf⟩ := B.match_plain P (Host.addrOf (k + 197)).toBitVec
  obtain ⟨hok, hr12S, hrsiS, hrdiS, hrdxS, hr13S⟩ := wFind_leaf
  refine walk_in P.acc.ok hp wFind hwf (henv_in0 (B.base P)) ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hr1, hdf1, hk1, hw1, hout1⟩ := B.callLeaf P hwf hm1 hok
  have hpre := B.callPre P hr1 hdf1 hk1 hw1
  have hrdi1 : reg st1.data .rdi = c.ga := (hm1.regs _ _ hrdiS).trans hrdi
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 268435456 := hm1.regs _ _ hrdxS
  have hrsi1 : reg st1.data .rsi = p.lane.toBitVec := (hm1.regs _ _ hrsiS).trans hr13
  have hr12_1 : reg st1.data .r12 = c.sa := henv_reg_ptr hm1 henv_base1 hr12S
  have hr13_1 : reg st1.data .r13 = p.lane.toBitVec := (hm1.regs _ _ hr13S).trans hr13
  refine call_in (env := henv c.F c.sa c.out st.data [] [] (fun _ ↦ 0) _) hpc1
    (hF σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1) ⟨⟨hpre, hrdi1, by rw [hrdx1]; decide⟩, B.segIn P (SegMem.observe_ranges _ _) hr1⟩
    (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st' h ↦ .done _ (.inr h)
  obtain ⟨σ2, h2, tb2, B2, hopt, hsv⟩ := B.ofCall P hr1 hk1 hw1 hout1 hpost
    (by rw [hrsp2, hr1]; exact P.ret80) rfl
  rw [hrsi1, hrdx1, k_eta] at hopt
  have B2' : Body c σ2 h2 s1 tb2 st2.data := ⟨B2, (hsv .r12 rfl).trans hr12_1⟩
  have hr13_2 : reg st2.data .r13 = p.lane.toBitVec := (hsv .r13 rfl).trans hr13_1
  have hinv : s1.mem.g.Inv := B2.on.held.inv
  -- `find`'s result below `MAX_CELLS`.
  have hlt : ∀ e, s1.mem.g.findBelow p (BitVec.ofNat 64 268435456).toNat = some e →
      e < 268435456 := fun e he ↦
    ((hinv.findBelow p (bound := (BitVec.ofNat 64 268435456).toNat) (by decide) e).1 he).1
  obtain ⟨hm2, hwf2⟩ := B2'.match_plain P (Host.addrOf (k + 204)).toBitVec
  obtain ⟨hok0, hw0, hok1, hrdiS1, hrsiS1, hrdxS1, hrbpS1, hr13S1⟩ := wFound_leaf
  refine walk_in P.acc.ok hp wFound hwf2 (henv_in0 (B2.base P)) ⟨trivial, rfl, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, hc, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc, hpc3⟩ ↦ ?_, trivial⟩
  · -- `None`: `NotAGPower`.
    have hc' : (!CmpOp.apply .eq .W32 (reg st2.data .rax) (BitVec.ofNat 64 1)) = true := hc.1
    rw [eq1_flag hopt.1] at hc'
    have hnone : s1.mem.g.findBelow p (BitVec.ofNat 64 268435456).toNat = none := by
      revert hc'
      cases s1.mem.g.findBelow p (BitVec.ofNat 64 268435456).toNat <;> simp
    have ht := tag_written hm3 henv_out (by decide) hw0
    obtain ⟨g1, g2, g3⟩ := B2.ret P hwf2 hm3 hpc3 hok0 (ret := fun _ m' ↦
      ∃ t, WordAt m'.dmem c.out 4 t ∧ (t = 2 ∨ t = 3)) fun _ ↦ ⟨3, ht, .inr rfl⟩
    refine .done _ (.inl ⟨g1, g2, ?_⟩)
    rw [heapBase_find_none hkp hlook hcache hnone]
    exact ⟨_, (observe_rows c.s c.cell).1, (observe_rows c.s c.cell).2.2, g3⟩
  -- `Some e`: the cache's insert.
  have hc' : (!CmpOp.apply .eq .W32 (reg st2.data .rax) (BitVec.ofNat 64 1)) = false := hc.1
  rw [eq1_flag hopt.1] at hc'
  obtain ⟨e, hsome⟩ : ∃ e, s1.mem.g.findBelow p (BitVec.ofNat 64 268435456).toNat = some e := by
    revert hc'
    cases s1.mem.g.findBelow p (BitVec.ofNat 64 268435456).toNat <;> simp
  have he := hlt e hsome
  have hrdx2 := hopt.2 e hsome
  obtain ⟨hr3, hdf3, hk3, hw3, hout3⟩ := B2.callLeaf P hwf2 hm3 hok1
  have hpre3 := B2.callPre P hr3 hdf3 hk3 hw3
  have hrdi3 : reg st3.data .rdi = c.sa + 192#64 := by
    show st3.data.regs.get64 .rdi = _
    rw [hm3.regs _ _ hrdiS1]
    show _ + BitVec.ofInt 64 192 = _
    rw [henv_base1]
    rfl
  have hrsi3 : reg st3.data .rsi = p.lane.toBitVec := (hm3.regs _ _ hrsiS1).trans hr13_2
  have hrdx3 : reg st3.data .rdx = reg st2.data .rdx := hm3.regs _ _ hrdxS1
  have hrbp3 : reg st3.data .rbp = BitVec.ofNat 64 e :=
    (hm3.regs _ _ hrbpS1).trans (trunc32_ofNat (by omega) hrdx2)
  refine call_in (env := henv c.F c.sa c.out st2.data [] [] (fun _ ↦ 0) _) hpc3
    (cacheInsert_segE hI σ2 c.sa h2 s1 c.pg c.pgt c.ga c.n c.gh tb2)
    ⟨⟨hpre3, hrdi3⟩, B2.cacheIn P hr3 hrdi3 hpre3.toSegOn, P.acc.sound.core (SegMem.observe_core _ _)⟩
    (fun st4 hpc4 hrsp4 hpost4 ↦ ?_) fun st' h ↦ .done _ (.inr h)
  have hnote : cacheNote s1 (cacheArgs st3.data).1 (cacheArgs st3.data).2 = noteCache s1 p e := by
    have e1 : (⟨UInt64.ofBitVec (reg st3.data .rsi)⟩ : K) = p := by rw [hrsi3]
    have e2 : (UInt32.ofBitVec ((reg st3.data .rdx).setWidth 32)).toNat = e := by
      rw [hrdx3, hrdx2]
      show (BitVec.ofNat 32 e).toNat = e
      rw [BitVec.toNat_ofNat]
      omega
    unfold cacheNote cacheArgs noteCache
    dsimp only
    rw [e1, e2]
  rw [hnote] at hpost4
  obtain ⟨σ3, h3, tb3, B3, -, hsv3⟩ := B2.ofCall P hr3 hk3 hw3 hout3 hpost4
    (by rw [hrsp4, hr3]; exact P.ret80) rfl
  have hrbp4 : reg st4.data .rbp = BitVec.ofNat 64 e := (hsv3 .rbp rfl).trans hrbp3
  obtain ⟨hm4, hwf4⟩ := B3.match_ins P 0
  obtain ⟨hokI, hwI1, hwI2, hokI', -⟩ := wIns_leaf
  refine walk_in P.acc.ok hp wIns hwf4 (henv_in0 (B3.base P)) ⟨trivial, trivial, trivial⟩ hpc4 hm4
    ⟨fun st5 ⟨hm5, _, hpc5⟩ ↦ ?_, fun st5 ⟨_, hc5, _⟩ ↦ ?_, trivial⟩
  · -- `Ok e`.
    have ht := tag_written hm5 henv_out (by decide) hwI1
    have hv : (Sym.un .trunc .W32 (.reg .rbp)).eval
        (henv c.F c.sa c.out st4.data [] [] (fun _ ↦ 0) 0) = BitVec.ofNat 64 e :=
      trunc32_ofNat (by omega) (by
        show (reg st4.data .rbp).setWidth 32 = _
        rw [hrbp4]; exact setWidth32_ofNat e)
    have hw2 := hm5.wordAt_written (o := 4) (n := 4) henv_out (by decide) hwI2
      (by rw [hv, BitVec.toNat_ofNat]; omega)
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw2
    obtain ⟨g1, g2, g3⟩ := B3.ret P hwf4 hm5 hpc5 hokI (ret := fun _ m' ↦
      WordAt m'.dmem c.out 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (c.out + 4#64) 4 e)
      fun _ ↦ ⟨ht, hw2⟩
    refine .done _ (.inl ⟨g1, g2, ?_⟩)
    rw [heapBase_find_some hkp hlook hcache hsome]
    simp only [show e < maxCells from he, ↓reduceIte]
    exact g3
  · -- An exponent past `MAX_CELLS`: excluded.
    have hc5' : ((CmpOp.apply .ult .W32 (reg st4.data .rbp) (BitVec.ofNat 64 268435455)) ||
        CmpOp.apply .eq .W32 (reg st4.data .rbp) (BitVec.ofNat 64 268435455)) = false := hc5.1
    rw [hrbp4, ult32_ofNat (by omega) (by decide), eq32_ofNat (by omega) (by decide)] at hc5'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc5'
    omega

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
